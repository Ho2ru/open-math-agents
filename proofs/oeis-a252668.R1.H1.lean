import OMAReductions.R_oeis_a252668_R1

/-!
# Digit-sum divisibility through the 900th prime

The increasing enumeration identifies the first 900 primes by a verified
odd-prime sieve. For each index from 3 through 900 the exponent table gives
a power of five whose decimal digit sum is divisible by that prime.
Splitting the digits into blocks speeds up the kernel checks. An odd prime
dividing the full digit sum still divides its odd part.
-/

namespace A252668Periodic

/-- Start with bit zero and double the number of consecutive marked multiples
at each step. Keep only the positions below the requested cap. -/
def repeatMask (cap d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      let previous := repeatMask cap d k
      let offset := d * 2 ^ k
      if offset < cap then
        (previous ||| (previous <<< offset)) &&& (2 ^ cap - 1)
      else previous

/-- On or beyond the shift, the index quotient decreases by exactly the
number of multiples encoded in the previous mask. -/
private theorem shifted_quotient_iff {d width i : ℕ}
    (hd : 0 < d) (hle : d * width ≤ i) :
    (d ∣ i - d * width ∧ (i - d * width) / d < width) ↔
      d ∣ i ∧ i / d < width + width := by
  have hsum : i - d * width + d * width = i := Nat.sub_add_cancel hle
  have hmultiple : d ∣ d * width := dvd_mul_right d width
  have hdvd : d ∣ i - d * width ↔ d ∣ i := by
    constructor
    · intro h
      rw [← hsum]
      exact dvd_add h hmultiple
    · intro h
      exact Nat.dvd_sub h hmultiple
  have hdiv : i / d = (i - d * width) / d + width := calc
    i / d = (i - d * width + d * width) / d := congrArg (fun a => a / d) hsum.symm
    _ = (i - d * width) / d + width := Nat.add_mul_div_left _ _ hd
  rw [hdvd, hdiv]
  exact and_congr_right (fun _ => by omega)

theorem testBit_repeatMask {cap d k i : ℕ} (hd : 0 < d) (hi : i < cap) :
    (repeatMask cap d k).testBit i = true ↔ d ∣ i ∧ i / d < 2 ^ k := by
  induction k generalizing i with
  | zero =>
    simp only [repeatMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hdvd, hdiv⟩
      have hzero : i / d = 0 := Nat.lt_one_iff.mp hdiv
      have hmul := Nat.div_mul_cancel hdvd
      simpa only [hzero, zero_mul] using hmul.symm
  | succ k ih =>
    let width : ℕ := 2 ^ k
    let offset : ℕ := d * width
    have previous_bit {j : ℕ} (hj : j < cap) :
        (repeatMask cap d k).testBit j = true ↔ d ∣ j ∧ j / d < width :=
      ih (i := j) hj
    have hpow : 2 ^ (k + 1) = width + width := by
      simp only [width, pow_succ, mul_two]
    have quotient_lt (h : i < offset) : i / d < width :=
      (Nat.div_lt_iff_lt_mul hd).2 (by simpa only [offset, mul_comm] using h)
    change (if offset < cap then
      ((repeatMask cap d k) ||| ((repeatMask cap d k) <<< offset)) &&& (2 ^ cap - 1)
      else repeatMask cap d k).testBit i = true ↔ d ∣ i ∧ i / d < 2 ^ (k + 1)
    rw [hpow]
    by_cases hshift : offset < cap
    · have hmask : (2 ^ cap - 1 : ℕ).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hi
      rw [if_pos hshift, Nat.testBit_and, hmask, Bool.and_true,
        Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, previous_bit hi]
      by_cases hbelow : i < offset
      · have hsmall := quotient_lt hbelow
        have hwide : i / d < width + width := hsmall.trans_le (Nat.le_add_right _ _)
        simp only [hsmall, hwide, Nat.not_le.mpr hbelow, false_and, or_false]
      · have hle : offset ≤ i := Nat.le_of_not_gt hbelow
        have hlarge : width ≤ i / d :=
          (Nat.le_div_iff_mul_le hd).2 (by simpa only [offset, mul_comm] using hle)
        have hrest : i - offset < cap := (Nat.sub_le _ _).trans_lt hi
        simp only [not_lt_of_ge hlarge, and_false, false_or, hle, true_and]
        rw [previous_bit hrest]
        exact shifted_quotient_iff (width := width) hd hle
    · have hbelow : i < offset := hi.trans_le (Nat.le_of_not_gt hshift)
      have hsmall := quotient_lt hbelow
      have hwide : i / d < width + width := hsmall.trans_le (Nat.le_add_right _ _)
      rw [if_neg hshift, previous_bit hi]
      simp only [hsmall, hwide]

end A252668Periodic

namespace A252668Sieve

open A252668Periodic

def size : ℕ := 3498

private def trialDivisors : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83
]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem trial_valid : ∀ d ∈ trialDivisors, 3 ≤ d ∧ Odd d := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem trial_complete : ∀ d : Fin 84,
    d.val.Prime → d.val ≠ 2 → d.val ∈ trialDivisors := by
  decide +kernel

private def start (d : ℕ) : ℕ := (d * d - 3) / 2

private def divisorRow (d : ℕ) : ℕ := repeatMask size d 12 <<< start d

/-- The row for d marks the odd multiples of d beginning at d squared. -/
private theorem divisorRow_bit {d i : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hi : i < size) :
    (divisorRow d).testBit i = true ↔ d * d ≤ 2 * i + 3 ∧ d ∣ 2 * i + 3 := by
  have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
  have hsqmod : d * d % 2 = 1 := by
    rw [Nat.mul_mod, hmod]
  have hsq_min : 3 ≤ d * d := by
    have hmul := Nat.mul_le_mul hd hd
    omega
  have hstart : 2 * start d + 3 = d * d := by
    unfold start
    omega
  have hsub : i - start d < size := (Nat.sub_le _ _).trans_lt hi
  have hquot : (i - start d) / d < 2 ^ 12 := by
    have hle := (Nat.div_le_self (i - start d) d).trans (Nat.sub_le i (start d))
    norm_num [size] at hi ⊢
    omega
  rw [divisorRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repeatMask (by omega : 0 < d) hsub]
  simp only [hquot, and_true]
  constructor
  · rintro ⟨hle, hdiv⟩
    have hsum : 2 * i + 3 = d * d + 2 * (i - start d) := by omega
    refine ⟨by omega, ?_⟩
    rw [hsum]
    exact dvd_add (dvd_mul_right d d) (dvd_mul_of_dvd_right hdiv 2)
  · rintro ⟨hle, hdiv⟩
    have hi' : start d ≤ i := by omega
    refine ⟨hi', ?_⟩
    have hdiff : 2 * i + 3 - d * d = 2 * (i - start d) := by omega
    have htwo := Nat.dvd_sub hdiv (dvd_mul_right d d)
    rw [hdiff] at htwo
    exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left htwo

private def divisorMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => divisorRow d ||| divisorMask ds

private theorem divisorMask_bit {i : ℕ} (ds : List ℕ) :
    (divisorMask ds).testBit i = true ↔ ∃ d ∈ ds, (divisorRow d).testBit i = true := by
  induction ds with
  | nil => simp [divisorMask]
  | cons d ds ih =>
    rw [divisorMask, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact ⟨d, List.mem_cons_self, h⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · rintro ⟨e, he, h⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl h
      · exact Or.inr ⟨e, he, h⟩

private theorem marked_iff {i : ℕ} (hi : i < size) :
    (divisorMask trialDivisors).testBit i = true ↔ ¬ (2 * i + 3).Prime := by
  constructor
  · intro hmarked hprime
    obtain ⟨d, hdmem, hrow⟩ := (divisorMask_bit _).mp hmarked
    obtain ⟨hd, hodd⟩ := trial_valid d hdmem
    obtain ⟨hsq, hdiv⟩ := (divisorRow_bit hd hodd hi).mp hrow
    have hproper : d < d * d := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (show 0 < d by omega)
    rcases (Nat.dvd_prime hprime).mp hdiv with heq | heq
    · omega
    · exact (ne_of_lt (hproper.trans_le hsq)) heq
  · intro hcomposite
    let p := (2 * i + 3).minFac
    have hprime : p.Prime := Nat.minFac_prime (by omega : 2 * i + 3 ≠ 1)
    have hdvd : p ∣ 2 * i + 3 := Nat.minFac_dvd _
    have hsq : p * p ≤ 2 * i + 3 := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < 2 * i + 3) hcomposite
    have hnot_two : p ≠ 2 := by
      intro eq
      have hd := Nat.mod_eq_zero_of_dvd hdvd
      rw [eq] at hd
      omega
    have hbound : p < 84 := by
      by_contra h
      have hle := Nat.mul_le_mul (show 84 ≤ p by omega) (show 84 ≤ p by omega)
      norm_num [size] at hi hle
      omega
    have hmem := trial_complete ⟨p, hbound⟩ hprime hnot_two
    obtain ⟨hp, hodd⟩ := trial_valid p hmem
    exact (divisorMask_bit _).mpr ⟨p, hmem, (divisorRow_bit hp hodd hi).mpr ⟨hsq, hdvd⟩⟩

private def fullMask : ℕ := 2 ^ size - 1

private def computedMask : ℕ :=
  fullMask ^^^ (divisorMask trialDivisors &&& fullMask)

def primeMask : ℕ :=
  0x24494c300025101064808b4010c301800a0426184832020104402990d008800108a0180120022124c84892430426484022916002104430882184902522014012000810500480c329941224845000268024229021b4c04000422920014c160164009a41a4492000502102480c82002d008221140900049304a0110406194902c244b04240824200040a0cb4004402980410484996020124404830016902180494806082402122184000890c32186190800806812c041304809801325820040141965008a0434086012810c80124422902c101244a4086106132c24110036880802406030c141949300041b0022890520d00080c200941208a0510c001928104224844029128101a60840a2184d12d24584082880c100265108040029104a04904a69025320060a48b0116022500100886980c10d82420430916912006030092086d204044108348049221821a0034802132ca05144a4110412d841344b4084022480004c169960108264a0892110c009224b4026184c328244940928845005a05a04361821028a45244221128325841a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem primeMask_eq : primeMask = computedMask := by
  decide +kernel

theorem primeMask_bit {i : ℕ} (hi : i < size) :
    primeMask.testBit i = true ↔ (2 * i + 3).Prime := by
  have hfull : fullMask.testBit i = true := by
    rw [fullMask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have hflip : computedMask.testBit i = true ↔
      ¬ (divisorMask trialDivisors).testBit i = true := by
    simp only [computedMask, Nat.testBit_xor, Nat.testBit_and, hfull, Bool.and_true]
    cases (divisorMask trialDivisors).testBit i <;> decide
  rw [primeMask_eq, hflip, marked_iff hi]
  exact not_not

end A252668Sieve

namespace A252668Nth

/-- Adjacent comparisons suffice for an increasing finite enumeration. -/
theorem strictMono_of_adjacent {count : ℕ} (values : Fin count → ℕ)
    (hstep : ∀ i : Fin count, ∀ hi : i.val + 1 < count,
      values i < values ⟨i.val + 1, hi⟩) : StrictMono values := by
  cases count with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ count =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact hstep i.castSucc i.succ.isLt

/-- In an increasing enumeration of the primes below a bound, the primes
strictly below the value at index `i` are indexed by `Fin i.val`. -/
theorem nth_eq_of_enumeration {count bound : ℕ} (values : Fin count → ℕ)
    (hmono : StrictMono values)
    (hcover : ∀ p : ℕ, (∃ i : Fin count, values i = p) ↔ p.Prime ∧ p < bound)
    (i : Fin count) : Nat.nth Nat.Prime i.val = values i := by
  have value_prime (j : Fin count) : (values j).Prime ∧ values j < bound :=
    (hcover (values j)).mp ⟨j, rfl⟩
  let lower (j : Fin i.val) : Fin count := ⟨j.val, j.isLt.trans i.isLt⟩
  let enumerate (j : Fin i.val) : {p : ℕ // p < values i ∧ p.Prime} :=
    ⟨values (lower j), hmono (show lower j < i from j.isLt), (value_prime (lower j)).1⟩
  have hinj : Function.Injective enumerate := by
    intro j k h
    have hval : values (lower j) = values (lower k) :=
      congrArg (fun p : {p : ℕ // p < values i ∧ p.Prime} => p.val) h
    apply Fin.ext
    exact congrArg (fun t : Fin count => t.val) (hmono.injective hval)
  have hsurj : Function.Surjective enumerate := by
    intro p
    obtain ⟨j, hj⟩ := (hcover p.val).mpr ⟨p.property.2, p.property.1.trans (value_prime i).2⟩
    have hlt : j < i := hmono.lt_iff_lt.mp (by rw [hj]; exact p.property.1)
    exact ⟨⟨j.val, hlt⟩, Subtype.ext hj⟩
  have hcount : Nat.count Nat.Prime (values i) = i.val := by
    letI : Fintype {p : ℕ // p < values i ∧ p.Prime} := Nat.CountSet.fintype Nat.Prime (values i)
    rw [Nat.count_eq_card_fintype, ← Fintype.card_congr (Equiv.ofBijective enumerate ⟨hinj, hsurj⟩),
      Fintype.card_fin]
  rw [← hcount]
  exact Nat.nth_count (value_prime i).1

end A252668Nth

namespace A252668PrimeList

open A252668Sieve A252668Nth

set_option maxRecDepth 40000 in
private def pages : Array (Array ℕ) := #[
  #[
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
    347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541
  ],
  #[
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
    647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
    761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
    881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
    1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
    1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223
  ],
  #[
    1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
    1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
    1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597,
    1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
    1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
    1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987
  ],
  #[
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099,
    2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243,
    2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
    2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
    2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
    2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741
  ],
  #[
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
    2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
    3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
    3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
    3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463,
    3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571
  ],
  #[
    3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701,
    3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
    3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001,
    4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129,
    4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
    4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409
  ],
  #[
    4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549,
    4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691,
    4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861,
    4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993,
    4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119,
    5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279
  ],
  #[
    5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431,
    5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563,
    5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701,
    5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
    5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
    6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133
  ],
  #[
    6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
    6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397,
    6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577,
    6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
    6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871,
    6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997
  ]
]

def valueAt (i : ℕ) : ℕ :=
  let page := pages[i / 100]!
  page[i % 100]!

private def sieveList : List ℕ :=
  2 :: ((List.range size).filter fun i => primeMask.testBit i).map fun i => 2 * i + 3

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem list_eq : (List.range 900).map valueAt = sieveList := by
  decide +kernel

private theorem enumeration_cover (p : ℕ) :
    (∃ i : Fin 900, valueAt i.val = p) ↔ p.Prime ∧ p < 6998 := by
  have hmem : (∃ i : Fin 900, valueAt i.val = p) ↔ p ∈ sieveList := by
    rw [← list_eq]
    constructor
    · rintro ⟨i, eq⟩
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, eq⟩
    · intro hi
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp hi
      exact ⟨⟨i, List.mem_range.mp hi⟩, eq⟩
  rw [hmem, sieveList, List.mem_cons]
  constructor
  · rintro (rfl | hm)
    · exact ⟨Nat.prime_two, by decide⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hi, hbit⟩ := List.mem_filter.mp hi
      have hiSize := List.mem_range.mp hi
      refine ⟨(primeMask_bit hiSize).mp hbit, ?_⟩
      norm_num [size] at hiSize
      omega
  · rintro ⟨hp, hpmax⟩
    rcases hp.eq_two_or_odd with heq | hodd
    · exact Or.inl heq
    · right
      have hpmin := hp.two_le
      let i := (p - 3) / 2
      have hi : i < size := by
        dsimp [i, size]
        omega
      have eq : 2 * i + 3 = p := by dsimp [i]; omega
      exact List.mem_map.mpr ⟨i,
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, (primeMask_bit hi).mpr (eq.symm ▸ hp)⟩, eq⟩

private def rowValid (i : ℕ) : Bool :=
  if i < 899 then decide (valueAt i < valueAt (i + 1)) else true

private def groupValid (b : ℕ) : Bool :=
  (List.range 50).all (fun j => rowValid (50 * b + j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem groups_valid (b : Fin 18) : groupValid b.val = true := by
  fin_cases b <;> decide +kernel

private theorem adjacent {i : ℕ} (hi : i < 899) : valueAt i < valueAt (i + 1) := by
  let b : Fin 18 := ⟨i / 50, by omega⟩
  have hm : i % 50 ∈ List.range 50 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (groups_valid b) (i % 50) hm
  change rowValid (50 * (i / 50) + i % 50) = true at h
  rw [Nat.div_add_mod] at h
  simpa only [rowValid, if_pos hi, decide_eq_true_eq] using h

private theorem value_mono : StrictMono (fun i : Fin 900 => valueAt i.val) := by
  apply strictMono_of_adjacent
  intro i hi
  exact adjacent (by omega : i.val < 899)

theorem nth_at {i : ℕ} (hi : i < 900) : Nat.nth Nat.Prime i = valueAt i :=
  nth_eq_of_enumeration (fun j : Fin 900 => valueAt j.val)
    value_mono enumeration_cover ⟨i, hi⟩

theorem prime_at {i : ℕ} (hi : i < 900) : (valueAt i).Prime :=
  ((enumeration_cover _).mp ⟨⟨i, hi⟩, rfl⟩).1

theorem not_two_at {i : ℕ} (hi : i < 900) (hpos : 0 < i) : valueAt i ≠ 2 := by
  have h : valueAt 0 < valueAt i :=
    value_mono (show (⟨0, by decide⟩ : Fin 900) < ⟨i, hi⟩ from hpos)
  have hfirst : valueAt 0 = 2 := by decide +kernel
  rw [hfirst] at h
  omega

end A252668PrimeList
namespace A252668Digits

private theorem sum_of_decimal_digits (digits : List ℕ) (h : ∀ d ∈ digits, d < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 digits)).sum = digits.sum :=
  Nat.sum_digits_ofDigits_eq_sum (l := digits.length) (by decide : 1 < (10 : ℕ)) ⟨rfl, h⟩

/-- Splitting at a power of ten separates the digit list into a take and
a drop. Interpreting either list as a number preserves its digit sum. -/
private theorem sum_split (k n : ℕ) :
    (Nat.digits 10 (n % 10 ^ k)).sum + (Nat.digits 10 (n / 10 ^ k)).sum =
      (Nat.digits 10 n).sum := by
  have hbound (d : ℕ) (hd : d ∈ Nat.digits 10 n) : d < 10 :=
    Nat.digits_lt_base (by decide) hd
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ (10 : ℕ)),
    Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ (10 : ℕ)),
    sum_of_decimal_digits ((Nat.digits 10 n).take k)
      (fun d hd => hbound d (List.mem_of_mem_take hd)),
    sum_of_decimal_digits ((Nat.digits 10 n).drop k)
      (fun d hd => hbound d (List.mem_of_mem_drop hd)),
    ← List.sum_append_nat, List.take_append_drop]

end A252668Digits

namespace A252668Digits

/-- Recursively split into halves at powers of 10, with at most nine
digits in a base case at the intended input sizes. -/
def digitSumBalanced : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 10 n).sum
  | d + 1, n =>
    let width := 9 * 2 ^ d
    let base := 10 ^ width
    if n < base then digitSumBalanced d n
    else digitSumBalanced d (n % base) + digitSumBalanced d (n / base)

theorem digitSumBalanced_eq (d n : ℕ) :
    digitSumBalanced d n = (Nat.digits 10 n).sum := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [digitSumBalanced]
    by_cases h : n < 10 ^ (9 * 2 ^ d)
    · rw [if_pos h, ih]
    · rw [if_neg h, ih, ih]
      exact sum_split (9 * 2 ^ d) n

end A252668Digits

namespace A252668Digits

/-- An odd prime divisor survives division by the full power of two. -/
theorem dvd_odd_part {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ d) :
    p ∣ d / 2 ^ padicValNat 2 d := by
  have hfactor : (d / 2 ^ padicValNat 2 d) * 2 ^ padicValNat 2 d = d :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  have hproduct : p ∣ (d / 2 ^ padicValNat 2 d) * 2 ^ padicValNat 2 d := by
    rwa [hfactor]
  exact (hp.dvd_mul.mp hproduct).resolve_right fun hpow =>
    hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hpow)

end A252668Digits

namespace A252668Proof

open A252668PrimeList A252668Digits

private def exponentPages : Array (Array ℕ) := #[
  #[
    1, 2, 5, 4, 14, 6, 7, 16, 21, 23, 24, 57, 109, 32,
    19, 20, 22, 186, 177, 26, 29, 27, 61, 236, 34, 160, 36, 78,
    54, 194, 41, 87, 43, 44, 188, 253, 55, 118, 229, 66, 59, 70,
    69, 60, 58, 508, 279, 147, 81, 610, 74, 325, 85, 101, 75, 179,
    459, 369, 100, 97, 463, 91, 193, 95, 205, 422, 548, 110, 125, 218,
    265, 488, 263, 626, 131, 239, 133, 112, 127, 552, 129, 550, 134, 531,
    284, 146, 143, 142, 730, 304, 317, 776, 333, 153, 157, 165, 706, 156,
    690, 886
  ],
  #[
    1789, 358, 178, 712, 918, 189, 187, 391, 381, 389, 384, 1583, 1003, 197,
    196, 416, 414, 221, 2014, 212, 861, 219, 427, 3738, 876, 1589, 1125, 226,
    4458, 217, 465, 958, 953, 1752, 255, 238, 235, 542, 479, 2621, 567, 2058,
    1120, 275, 260, 1053, 274, 1925, 543, 285, 1138, 564, 3720, 2035, 2078, 2113,
    2403, 600, 3011, 1237, 298, 303, 1175, 1245, 2186, 655, 306, 301, 311, 346,
    1295, 326, 292, 337, 1350, 321, 318, 715, 344, 341, 322, 1363, 1409, 688,
    1378, 751, 747, 752, 689, 1485, 360, 1419, 2639, 2661, 2640, 1899, 1557, 758,
    403, 3968
  ],
  #[
    1622, 787, 399, 1609, 456, 409, 832, 406, 5302, 433, 4136, 820, 1649, 871,
    1670, 449, 1759, 445, 2195, 442, 894, 468, 864, 925, 940, 471, 883, 2304,
    472, 1864, 5145, 936, 949, 467, 448, 513, 6113, 483, 473, 510, 478, 9198,
    493, 2484, 1013, 499, 496, 477, 2072, 998, 1050, 482, 1012, 2596, 480, 1027,
    2626, 2062, 1093, 527, 8989, 2128, 2129, 2691, 549, 539, 1077, 5994, 538, 534,
    2226, 556, 544, 570, 2231, 530, 558, 4544, 1182, 1155, 587, 1255, 2360, 1154,
    606, 637, 4721, 1220, 629, 1232, 3116, 1224, 1195, 619, 602, 653, 1244, 1261,
    3221, 675
  ],
  #[
    2554, 1242, 6993, 672, 3180, 3197, 3242, 1319, 1324, 699, 2637, 1311, 663, 1307,
    3306, 7248, 662, 661, 2730, 1347, 2677, 2716, 1312, 708, 6864, 1393, 2859, 9109,
    704, 709, 722, 749, 2854, 723, 5006, 721, 736, 1457, 1441, 743, 703, 1435,
    3684, 1418, 750, 764, 1480, 3748, 1527, 1523, 757, 5260, 1503, 753, 3752, 1532,
    775, 3045, 770, 8452, 3091, 1558, 768, 3132, 1594, 780, 8016, 17655, 822, 781,
    1570, 814, 810, 1656, 843, 1655, 831, 848, 3327, 847, 3310, 4272, 8380, 795,
    3324, 3320, 834, 829, 1741, 839, 3397, 1711, 3447, 4301, 828, 1720, 1737, 877,
    868, 1754
  ],
  #[
    1713, 6255, 885, 1763, 3660, 905, 856, 875, 1777, 3555, 921, 920, 874, 15354,
    6335, 914, 1856, 1806, 911, 4591, 929, 1878, 3712, 913, 1912, 927, 972, 1870,
    1923, 1890, 9688, 10688, 3896, 1898, 6766, 1979, 962, 6746, 1968, 1960, 7873, 1962,
    4899, 4982, 8197, 7109, 13096, 1048, 5077, 10051, 1059, 2046, 2049, 1023, 1046, 5148,
    988, 5116, 4150, 7308, 1051, 1028, 5219, 1092, 4182, 1073, 2210, 4216, 8443, 2102,
    1115, 7602, 4295, 2137, 1087, 2131, 2166, 4323, 8767, 1067, 8775, 5588, 1100, 2140,
    7662, 5548, 5493, 5533, 1118, 11373, 1146, 17739, 2290, 1162, 1158, 7903, 7944, 4572,
    5680, 2303
  ],
  #[
    1139, 4656, 14954, 5788, 8121, 4538, 4672, 1160, 1183, 2372, 12719, 1189, 15148, 9275,
    1181, 1152, 2344, 1188, 5985, 2379, 1221, 1225, 1172, 2390, 5999, 4963, 2346, 6098,
    2437, 1281, 1204, 1173, 4852, 4989, 2569, 2428, 2483, 8714, 8673, 1277, 1264, 2522,
    8817, 10073, 4954, 2604, 4998, 10004, 2520, 1322, 1271, 1287, 6392, 1268, 1276, 14168,
    1278, 1310, 9069, 2656, 13117, 1298, 6407, 6489, 1309, 5232, 2776, 2612, 2643, 22482,
    1290, 2705, 5394, 1335, 2646, 1358, 5479, 6733, 2704, 1336, 6722, 5409, 2715, 2772,
    9568, 9461, 6716, 1372, 5442, 2720, 5482, 1373, 2699, 1364, 11208, 11322, 2736, 2792,
    1379, 11203
  ],
  #[
    2841, 2783, 5495, 5667, 1449, 5641, 2849, 1421, 9904, 1414, 5665, 6979, 2898, 14453,
    1444, 1454, 1462, 2902, 16199, 2887, 7289, 2991, 11894, 29379, 2846, 1489, 2983, 3033,
    1482, 1469, 11844, 2944, 15049, 1465, 7593, 3039, 1533, 1521, 1508, 3021, 1515, 1470,
    1519, 12200, 1504, 1520, 1511, 1502, 6112, 10837, 15513, 1529, 7893, 10974, 1537, 1593,
    10856, 7838, 3088, 1542, 1544, 6361, 1560, 6305, 6340, 6402, 7835, 1587, 11139, 1616,
    3230, 16056, 1569, 3208, 11348, 8101, 11349, 1613, 1627, 1592, 1618, 6502, 1640, 6457,
    3336, 3275, 8162, 6572, 3342, 3393, 3307, 1700, 1643, 3291, 1677, 6707, 1659, 3288,
    1718, 1687
  ],
  #[
    3352, 1719, 3339, 1705, 6748, 3414, 1707, 3438, 3418, 3458, 12070, 17200, 3476, 3497,
    17212, 3455, 3354, 1736, 3477, 13926, 7001, 3457, 3514, 3526, 27918, 29808, 1775, 8813,
    1722, 1729, 7100, 23026, 1772, 7053, 1842, 7137, 1730, 12411, 14303, 17956, 1791, 3587,
    1831, 9027, 1803, 1774, 3539, 3612, 7226, 14488, 3634, 1804, 1833, 3647, 1802, 20279,
    1807, 14785, 3642, 7515, 7429, 7482, 3705, 9243, 3718, 3674, 1836, 1874, 1853, 1869,
    7456, 1859, 3669, 13171, 7507, 7552, 1879, 1875, 1936, 3780, 3874, 3783, 3848, 15270,
    2024, 9497, 1947, 1885, 3767, 7728, 3885, 15454, 13510, 7681, 9696, 7774, 9708, 25418,
    1987, 7880
  ],
  #[
    13696, 1929, 27476, 3973, 1961, 1980, 3943, 1931, 1992, 4025, 2033, 1977, 7967, 4009,
    7904, 1999, 7981, 3971, 10056, 10120, 1957, 2039, 2034, 2000, 8035, 2071, 1952, 22377,
    4085, 8124, 1953, 8184, 2074, 1998, 2077, 14386, 2036, 2009, 8206, 10254, 2011, 2104,
    2080, 2067, 14588, 2087, 8389, 4163, 8376, 10386, 4162, 8434, 4131, 10637, 8523, 8479,
    4157, 10607, 10627, 4174, 8528, 4356, 2096, 14916, 10724, 2106, 2143, 2135, 2146, 2147,
    10829, 2149, 14884, 2163, 8644, 8729, 2144, 2171, 23825, 4358, 2191, 4312, 10907, 28344,
    11132, 2182, 17550, 10904, 4256, 17667, 2273, 8888, 8854, 4422, 15505, 9013, 2222, 2206
  ]
]

private def exponent (i : ℕ) : ℕ :=
  let page := exponentPages[i / 100]!
  page[i % 100]!

private def checkedAt (i : ℕ) : Bool :=
  if i < 898 then decide (valueAt (i + 2) ∣ digitSumBalanced 12 (5 ^ exponent i)) else true

private def checkedGroup (b : ℕ) : Bool :=
  (List.range 8).all fun j => checkedAt (8 * b + j)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem all_groups_checked (b : Fin 113) : checkedGroup b.val = true := by
  fin_cases b <;> decide +kernel

private theorem table_witness {i : ℕ} (hi : i < 898) :
    valueAt (i + 2) ∣ digitSumBalanced 12 (5 ^ exponent i) := by
  let b : Fin 113 := ⟨i / 8, by omega⟩
  have hmem : i % 8 ∈ List.range 8 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (all_groups_checked b) (i % 8) hmem
  change checkedAt (8 * (i / 8) + i % 8) = true at h
  rw [Nat.div_add_mod] at h
  simpa only [checkedAt, if_pos hi, decide_eq_true_eq] using h

theorem bounded (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 900) :
    ∃ k : ℕ, Nat.nth Nat.Prime (n - 1) ∣
      (Nat.digits 10 (5 ^ k)).sum / 2 ^ padicValNat 2 (Nat.digits 10 (5 ^ k)).sum := by
  let k := exponent (n - 3)
  have hi : n - 1 < 900 := by omega
  have h := table_witness (by omega : n - 3 < 898)
  rw [(show n - 3 + 2 = n - 1 by omega), digitSumBalanced_eq] at h
  refine ⟨k, ?_⟩
  rw [nth_at hi]
  exact dvd_odd_part (prime_at hi) (not_two_at hi (by omega)) h

end A252668Proof

theorem OMA.solution : OMA.R_oeis_a252668_R1.H1 := by
  intro n hlo hhi
  simpa only [OMA.S_oeis_a252668.pr, OMA.S_oeis_a252668.s] using A252668Proof.bounded n hlo hhi
