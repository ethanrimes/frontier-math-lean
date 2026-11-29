import FrontierMath.OeisA398713Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Pratt certificates for the three linear-perfect witnesses. -/

namespace FrontierMath.A398713

set_option maxRecDepth 20000
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

private def modPower(m a e : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
    let half := modPower m a (e/2) fuel
    if e % 2 = 0 then (half*half) % m
    else ((half*half) % m * (a%m)) % m

private theorem modPower_eq (m a e fuel : Nat) (hf : e < 2^fuel) :
    modPower m a e fuel = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simp at hf; omega
    simp [he, modPower]
  | succ fuel ih =>
    have hh : e/2 < 2^fuel := by rw [Nat.pow_succ] at hf; omega
    simp only [modPower, ih _ hh]
    by_cases hEven : e % 2 = 0
    · rw [if_pos hEven, ← Nat.mul_mod, ← Nat.pow_add]
      congr 2
      omega
    · rw [if_neg hEven]
      have hs := (Nat.mul_mod (a^(e/2)) (a^(e/2)) m).symm
      rw [hs, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.pow_succ]
      congr 2
      omega

private def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: tail => q^e * factorProduct tail

private theorem prime_divisor_mem {q : Nat} (hp : q.Prime)
    (factors : List (Nat × Nat)) (hf : ∀ r ∈ factors, r.1.Prime)
    (hd : q ∣ factorProduct factors) :
    ∃ e, (q,e) ∈ factors := by
  induction factors with
  | nil =>
    simp only [factorProduct] at hd
    exact False.elim (hp.ne_one (Nat.dvd_one.mp hd))
  | cons r tail ih =>
    rcases r with ⟨r,e⟩
    simp only [factorProduct] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hr := Nat.prime_eq_prime_of_dvd_pow hp (hf (r,e) (by simp)) h
      exact ⟨e, by simp [hr]⟩
    · have hh : ∀ r ∈ tail, r.1.Prime := fun r hr => hf r (by simp [hr])
      obtain ⟨i, hi⟩ := ih hh h
      exact ⟨i, by simp [hi]⟩

/-- An element of order `p - 1` forces every nonzero residue modulo `p` to be a unit. -/
private theorem lucas (p : Nat) (hp : 1 < p) (a : ZMod p)
    (ha : a ^ (p-1) = 1)
    (hq : ∀ q : Nat, q.Prime → q ∣ p-1 → a ^ ((p-1)/q) ≠ 1) :
    p.Prime := by
  let : NeZero p := ⟨by omega⟩
  let : Fact (1 < p) := ⟨hp⟩
  have ha' : a * a^(p-2) = 1 := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ha]
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne a _ ha'
  have hOrder : orderOf a = p-1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) ha hq
  have hOrder' : orderOf u = p-1 := by
    calc
      orderOf u = orderOf a :=
        (orderOf_injective (Units.coeHom _) Units.val_injective u).symm
      _ = p-1 := hOrder
  have hCard : p-1 ≤ Fintype.card (ZMod p)ˣ :=
    hOrder' ▸ orderOf_le_card_univ (x := u)
  let f (v : (ZMod p)ˣ) : Fin (p-1) := ⟨(v : ZMod p).val - 1, by
    have := ZMod.val_lt (v : ZMod p)
    omega⟩
  have hPos (v : (ZMod p)ˣ) : 0 < (v : ZMod p).val :=
    ZMod.val_pos.mpr v.ne_zero
  have hInj : Function.Injective f := by
    intro v w h
    apply Units.val_injective
    apply ZMod.val_injective p
    have hv := hPos v
    have hw := hPos w
    have hh := congrArg Fin.val h
    change (v : ZMod p).val - 1 = (w : ZMod p).val - 1 at hh
    omega
  refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
  intro d hd hdp hdiv
  let residue : Fin (p-1) := ⟨d-1, by omega⟩
  have hMissing : residue ∉ Set.range f := by
    rintro ⟨v, hv⟩
    have hh := congrArg Fin.val hv
    change (v : ZMod p).val - 1 = d - 1 at hh
    have hVal : (v : ZMod p) = (d : ZMod p) := by
      apply ZMod.val_injective p
      rw [ZMod.val_natCast_of_lt hdp]
      have := hPos v
      omega
    have hUnit : IsUnit (d : ZMod p) := ⟨v, hVal⟩
    have hGcd : d.gcd p = 1 := (ZMod.isUnit_iff_coprime d p).mp hUnit
    rw [Nat.gcd_eq_left hdiv] at hGcd
    omega
  have hLt := Fintype.card_lt_of_injective_of_notMem f hInj hMissing
  rw [Fintype.card_fin] at hLt
  omega

private theorem pratt (p a fuel : Nat) (factors : List (Nat × Nat))
    (hp : 1 < p) (hbound : p - 1 < 2^fuel)
    (hfactor : factorProduct factors = p - 1)
    (hprime : ∀ r ∈ factors, r.1.Prime)
    (hpow : modPower p a (p-1) fuel = 1)
    (hres : factors.all (fun r => modPower p a ((p-1)/r.1) fuel != 1) = true) :
    p.Prime := by
  apply lucas p hp (a : ZMod p)
  · rw [modPower_eq _ _ _ _ hbound] at hpow
    have hcast := congrArg (fun x : Nat => (x : ZMod p)) hpow
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using hcast
  · intro q hq hd
    rw [← hfactor] at hd
    obtain ⟨e, he⟩ := prime_divisor_mem hq factors hprime hd
    have hcheck := (List.all_eq_true.mp hres) (q,e) he
    simp only [bne_iff_ne] at hcheck
    rw [modPower_eq _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hbound)] at hcheck
    intro hh
    have hv := congrArg ZMod.val (show ((a^((p-1)/q) : Nat) : ZMod p) = 1 by
      simpa only [Nat.cast_pow] using hh)
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hv
    exact hcheck hv

private theorem prime_3 : Nat.Prime 3 :=
  pratt 3 2 2 [(2, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two]) (by decide) (by decide)

private theorem prime_5 : Nat.Prime 5 :=
  pratt 5 2 3 [(2, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two]) (by decide) (by decide)

private theorem prime_7 : Nat.Prime 7 :=
  pratt 7 3 3 [(2, 1), (3, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_11 : Nat.Prime 11 :=
  pratt 11 2 4 [(2, 1), (5, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5]) (by decide) (by decide)

private theorem prime_13 : Nat.Prime 13 :=
  pratt 13 2 4 [(2, 2), (3, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_17 : Nat.Prime 17 :=
  pratt 17 3 5 [(2, 4)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two]) (by decide) (by decide)

private theorem prime_19 : Nat.Prime 19 :=
  pratt 19 2 5 [(2, 1), (3, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_23 : Nat.Prime 23 :=
  pratt 23 5 5 [(2, 1), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_11]) (by decide) (by decide)

private theorem prime_29 : Nat.Prime 29 :=
  pratt 29 2 5 [(2, 2), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_7]) (by decide) (by decide)

private theorem prime_31 : Nat.Prime 31 :=
  pratt 31 3 5 [(2, 1), (3, 1), (5, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5]) (by decide) (by decide)

private theorem prime_37 : Nat.Prime 37 :=
  pratt 37 2 6 [(2, 2), (3, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_41 : Nat.Prime 41 :=
  pratt 41 6 6 [(2, 3), (5, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5]) (by decide) (by decide)

private theorem prime_43 : Nat.Prime 43 :=
  pratt 43 3 6 [(2, 1), (3, 1), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7]) (by decide) (by decide)

private theorem prime_47 : Nat.Prime 47 :=
  pratt 47 5 6 [(2, 1), (23, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_23]) (by decide) (by decide)

private theorem prime_59 : Nat.Prime 59 :=
  pratt 59 2 6 [(2, 1), (29, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_29]) (by decide) (by decide)

private theorem prime_67 : Nat.Prime 67 :=
  pratt 67 2 7 [(2, 1), (3, 1), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_11]) (by decide) (by decide)

private theorem prime_71 : Nat.Prime 71 :=
  pratt 71 7 7 [(2, 1), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_7]) (by decide) (by decide)

private theorem prime_73 : Nat.Prime 73 :=
  pratt 73 5 7 [(2, 3), (3, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_89 : Nat.Prime 89 :=
  pratt 89 3 7 [(2, 3), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_11]) (by decide) (by decide)

private theorem prime_101 : Nat.Prime 101 :=
  pratt 101 2 7 [(2, 2), (5, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5]) (by decide) (by decide)

private theorem prime_113 : Nat.Prime 113 :=
  pratt 113 3 7 [(2, 4), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_7]) (by decide) (by decide)

private theorem prime_131 : Nat.Prime 131 :=
  pratt 131 2 8 [(2, 1), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_13]) (by decide) (by decide)

private theorem prime_157 : Nat.Prime 157 :=
  pratt 157 5 8 [(2, 2), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_13]) (by decide) (by decide)

private theorem prime_193 : Nat.Prime 193 :=
  pratt 193 5 8 [(2, 6), (3, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_199 : Nat.Prime 199 :=
  pratt 199 3 8 [(2, 1), (3, 2), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_11]) (by decide) (by decide)

private theorem prime_227 : Nat.Prime 227 :=
  pratt 227 2 8 [(2, 1), (113, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_113]) (by decide) (by decide)

private theorem prime_233 : Nat.Prime 233 :=
  pratt 233 3 8 [(2, 3), (29, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_29]) (by decide) (by decide)

private theorem prime_241 : Nat.Prime 241 :=
  pratt 241 7 8 [(2, 4), (3, 1), (5, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5]) (by decide) (by decide)

private theorem prime_257 : Nat.Prime 257 :=
  pratt 257 3 9 [(2, 8)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two]) (by decide) (by decide)

private theorem prime_263 : Nat.Prime 263 :=
  pratt 263 5 9 [(2, 1), (131, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_131]) (by decide) (by decide)

private theorem prime_277 : Nat.Prime 277 :=
  pratt 277 5 9 [(2, 2), (3, 1), (23, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_23]) (by decide) (by decide)

private theorem prime_331 : Nat.Prime 331 :=
  pratt 331 3 9 [(2, 1), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_11]) (by decide) (by decide)

private theorem prime_379 : Nat.Prime 379 :=
  pratt 379 2 9 [(2, 1), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7]) (by decide) (by decide)

private theorem prime_397 : Nat.Prime 397 :=
  pratt 397 5 9 [(2, 2), (3, 2), (11, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_11]) (by decide) (by decide)

private theorem prime_401 : Nat.Prime 401 :=
  pratt 401 3 9 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5]) (by decide) (by decide)

private theorem prime_613 : Nat.Prime 613 :=
  pratt 613 2 10 [(2, 2), (3, 2), (17, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_17]) (by decide) (by decide)

private theorem prime_757 : Nat.Prime 757 :=
  pratt 757 2 10 [(2, 2), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7]) (by decide) (by decide)

private theorem prime_769 : Nat.Prime 769 :=
  pratt 769 11 10 [(2, 8), (3, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_947 : Nat.Prime 947 :=
  pratt 947 2 10 [(2, 1), (11, 1), (43, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_11, prime_43]) (by decide) (by decide)

private theorem prime_1021 : Nat.Prime 1021 :=
  pratt 1021 10 10 [(2, 2), (3, 1), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_17]) (by decide) (by decide)

private theorem prime_1109 : Nat.Prime 1109 :=
  pratt 1109 2 11 [(2, 2), (277, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_277]) (by decide) (by decide)

private theorem prime_1153 : Nat.Prime 1153 :=
  pratt 1153 5 11 [(2, 7), (3, 2)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3]) (by decide) (by decide)

private theorem prime_1213 : Nat.Prime 1213 :=
  pratt 1213 2 11 [(2, 2), (3, 1), (101, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_101]) (by decide) (by decide)

private theorem prime_1447 : Nat.Prime 1447 :=
  pratt 1447 3 11 [(2, 1), (3, 1), (241, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_241]) (by decide) (by decide)

private theorem prime_1543 : Nat.Prime 1543 :=
  pratt 1543 5 11 [(2, 1), (3, 1), (257, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_257]) (by decide) (by decide)

private theorem prime_1657 : Nat.Prime 1657 :=
  pratt 1657 11 11 [(2, 3), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_23]) (by decide) (by decide)

private theorem prime_1877 : Nat.Prime 1877 :=
  pratt 1877 2 11 [(2, 2), (7, 1), (67, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_7, prime_67]) (by decide) (by decide)

private theorem prime_2939 : Nat.Prime 2939 :=
  pratt 2939 2 12 [(2, 1), (13, 1), (113, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_13, prime_113]) (by decide) (by decide)

private theorem prime_3209 : Nat.Prime 3209 :=
  pratt 3209 3 12 [(2, 3), (401, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_401]) (by decide) (by decide)

private theorem prime_5297 : Nat.Prime 5297 :=
  pratt 5297 3 13 [(2, 4), (331, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_331]) (by decide) (by decide)

private theorem prime_5441 : Nat.Prime 5441 :=
  pratt 5441 3 13 [(2, 6), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_17]) (by decide) (by decide)

private theorem prime_6131 : Nat.Prime 6131 :=
  pratt 6131 2 13 [(2, 1), (5, 1), (613, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_613]) (by decide) (by decide)

private theorem prime_9767 : Nat.Prime 9767 :=
  pratt 9767 5 14 [(2, 1), (19, 1), (257, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_19, prime_257]) (by decide) (by decide)

private theorem prime_20023 : Nat.Prime 20023 :=
  pratt 20023 3 15 [(2, 1), (3, 1), (47, 1), (71, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_47, prime_71]) (by decide) (by decide)

private theorem prime_29611 : Nat.Prime 29611 :=
  pratt 29611 3 15 [(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_7, prime_47]) (by decide) (by decide)

private theorem prime_41243 : Nat.Prime 41243 :=
  pratt 41243 2 16 [(2, 1), (17, 1), (1213, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_17, prime_1213]) (by decide) (by decide)

private theorem prime_50497 : Nat.Prime 50497 :=
  pratt 50497 5 16 [(2, 6), (3, 1), (263, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_263]) (by decide) (by decide)

private theorem prime_55579 : Nat.Prime 55579 :=
  pratt 55579 2 16 [(2, 1), (3, 1), (59, 1), (157, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_59, prime_157]) (by decide) (by decide)

private theorem prime_58603 : Nat.Prime 58603 :=
  pratt 58603 2 16 [(2, 1), (3, 1), (9767, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_9767]) (by decide) (by decide)

private theorem prime_82487 : Nat.Prime 82487 :=
  pratt 82487 5 17 [(2, 1), (41243, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_41243]) (by decide) (by decide)

private theorem prime_87623 : Nat.Prime 87623 :=
  pratt 87623 5 17 [(2, 1), (193, 1), (227, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_193, prime_227]) (by decide) (by decide)

private theorem prime_159407 : Nat.Prime 159407 :=
  pratt 159407 5 18 [(2, 1), (13, 1), (6131, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_13, prime_6131]) (by decide) (by decide)

private theorem prime_625969 : Nat.Prime 625969 :=
  pratt 625969 17 20 [(2, 4), (3, 5), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7, prime_23]) (by decide) (by decide)

private theorem prime_3229271 : Nat.Prime 3229271 :=
  pratt 3229271 11 22 [(2, 1), (5, 1), (11, 1), (31, 1), (947, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_11, prime_31, prime_947]) (by decide) (by decide)

private theorem prime_4668637 : Nat.Prime 4668637 :=
  pratt 4668637 2 23 [(2, 2), (3, 1), (7, 1), (55579, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7, prime_55579]) (by decide) (by decide)

private theorem prime_11114921 : Nat.Prime 11114921 :=
  pratt 11114921 6 24 [(2, 3), (5, 1), (241, 1), (1153, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_241, prime_1153]) (by decide) (by decide)

private theorem prime_12043103 : Nat.Prime 12043103 :=
  pratt 12043103 5 24 [(2, 1), (73, 1), (82487, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_73, prime_82487]) (by decide) (by decide)

private theorem prime_14812669 : Nat.Prime 14812669 :=
  pratt 14812669 2 24 [(2, 2), (3, 2), (13, 1), (31, 1), (1021, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_13, prime_31, prime_1021]) (by decide) (by decide)

private theorem prime_29150557 : Nat.Prime 29150557 :=
  pratt 29150557 2 25 [(2, 2), (3, 1), (757, 1), (3209, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_757, prime_3209]) (by decide) (by decide)

private theorem prime_40062017 : Nat.Prime 40062017 :=
  pratt 40062017 3 26 [(2, 6), (625969, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_625969]) (by decide) (by decide)

private theorem prime_544337509 : Nat.Prime 544337509 :=
  pratt 544337509 22 30 [(2, 2), (3, 1), (11, 1), (13, 3), (1877, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_11, prime_13, prime_1877]) (by decide) (by decide)

private theorem prime_862528549 : Nat.Prime 862528549 :=
  pratt 862528549 10 30 [(2, 2), (3, 1), (7, 1), (89, 1), (113, 1), (1021, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7, prime_89, prime_113, prime_1021]) (by decide) (by decide)

private theorem prime_2177350037 : Nat.Prime 2177350037 :=
  pratt 2177350037 2 32 [(2, 2), (544337509, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_544337509]) (by decide) (by decide)

private theorem prime_2340000577 : Nat.Prime 2340000577 :=
  pratt 2340000577 5 32 [(2, 6), (3, 5), (379, 1), (397, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_379, prime_397]) (by decide) (by decide)

private theorem prime_7332683353 : Nat.Prime 7332683353 :=
  pratt 7332683353 5 33 [(2, 3), (3, 1), (233, 1), (241, 1), (5441, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_233, prime_241, prime_5441]) (by decide) (by decide)

private theorem prime_16590189281 : Nat.Prime 16590189281 :=
  pratt 16590189281 6 34 [(2, 5), (5, 1), (7, 1), (14812669, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_7, prime_14812669]) (by decide) (by decide)

private theorem prime_255114924257 : Nat.Prime 255114924257 :=
  pratt 255114924257 3 38 [(2, 5), (199, 1), (40062017, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_199, prime_40062017]) (by decide) (by decide)

private theorem prime_203657947446223 : Nat.Prime 203657947446223 :=
  pratt 203657947446223 3 48 [(2, 1), (3, 2), (1543, 1), (7332683353, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_1543, prime_7332683353]) (by decide) (by decide)

private theorem prime_3426248031049171 : Nat.Prime 3426248031049171 :=
  pratt 3426248031049171 2 52 [(2, 1), (3, 2), (5, 1), (19, 1), (23, 1), (101, 1), (862528549, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_19, prime_23, prime_101, prime_862528549]) (by decide) (by decide)

private theorem prime_47099215564973381 : Nat.Prime 47099215564973381 :=
  pratt 47099215564973381 2 56 [(2, 2), (5, 1), (19, 1), (31, 1), (241, 1), (16590189281, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_5, prime_19, prime_31, prime_241, prime_16590189281]) (by decide) (by decide)

private theorem prime_84882858058486069 : Nat.Prime 84882858058486069 :=
  pratt 84882858058486069 6 57 [(2, 2), (3, 1), (7, 1), (17, 1), (233, 1), (255114924257, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7, prime_17, prime_233, prime_255114924257]) (by decide) (by decide)

private theorem prime_94198431129946763 : Nat.Prime 94198431129946763 :=
  pratt 94198431129946763 2 57 [(2, 1), (47099215564973381, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_47099215564973381]) (by decide) (by decide)

private theorem prime_282924172638780503 : Nat.Prime 282924172638780503 :=
  pratt 282924172638780503 5 58 [(2, 1), (41, 1), (5297, 1), (11114921, 1), (58603, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_41, prime_5297, prime_11114921, prime_58603]) (by decide) (by decide)

private theorem prime_6122794313933675855447 : Nat.Prime 6122794313933675855447 :=
  pratt 6122794313933675855447 5 73 [(2, 1), (19, 1), (31, 1), (37, 1), (41, 1), (3426248031049171, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_19, prime_31, prime_37, prime_41, prime_3426248031049171]) (by decide) (by decide)

private theorem prime_90095335866788541897247 : Nat.Prime 90095335866788541897247 :=
  pratt 90095335866788541897247 3 77 [(2, 1), (3, 1), (159407, 1), (94198431129946763, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_159407, prime_94198431129946763]) (by decide) (by decide)

private theorem prime_4707986266406709067798073 : Nat.Prime 4707986266406709067798073 :=
  pratt 4707986266406709067798073 5 82 [(2, 3), (7, 1), (29611, 1), (50497, 1), (4668637, 1), (12043103, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_7, prime_29611, prime_50497, prime_4668637, prime_12043103]) (by decide) (by decide)

private theorem prime_41116462788807804978854851 : Nat.Prime 41116462788807804978854851 :=
  pratt 41116462788807804978854851 2 86 [(2, 1), (3, 1), (5, 2), (3229271, 1), (84882858058486069, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_3229271, prime_84882858058486069]) (by decide) (by decide)

private theorem prime_164312526156059482687237733 : Nat.Prime 164312526156059482687237733 :=
  pratt 164312526156059482687237733 2 88 [(2, 2), (1657, 1), (87623, 1), (282924172638780503, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_1657, prime_87623, prime_282924172638780503]) (by decide) (by decide)

private theorem prime83 : Nat.Prime (2^105 + 77) :=
  pratt (2^105 + 77) 11 106 [(2, 2), (3, 1), (7, 1), (2939, 1), (164312526156059482687237733, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_7, prime_2939, prime_164312526156059482687237733]) (by decide) (by decide)

private theorem prime21 : Nat.Prime (2^143 + 141) :=
  pratt (2^143 + 141) 2 144 [(2, 2), (1447, 1), (20023, 1), (2340000577, 1), (41116462788807804978854851, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_1447, prime_20023, prime_2340000577, prime_41116462788807804978854851]) (by decide) (by decide)

private theorem prime_1221612077499287991310390083076993956861758558049811 : Nat.Prime 1221612077499287991310390083076993956861758558049811 :=
  pratt 1221612077499287991310390083076993956861758558049811 2 170 [(2, 1), (3, 3), (5, 1), (11, 1), (769, 1), (29150557, 1), (203657947446223, 1), (90095335866788541897247, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_11, prime_769, prime_29150557, prime_203657947446223, prime_90095335866788541897247]) (by decide) (by decide)

private theorem prime_31662224785453444899816114845816420422392886616754091 : Nat.Prime 31662224785453444899816114845816420422392886616754091 :=
  pratt 31662224785453444899816114845816420422392886616754091 10 175 [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1), (47, 1), (6122794313933675855447, 1), (4707986266406709067798073, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_5, prime_19, prime_41, prime_47, prime_6122794313933675855447, prime_4707986266406709067798073]) (by decide) (by decide)

private theorem prime56 : Nat.Prime (2^391 + 935) :=
  pratt (2^391 + 935) 19 392 [(2, 1), (3, 3), (1109, 1), (2177350037, 1), (1221612077499287991310390083076993956861758558049811, 1), (31662224785453444899816114845816420422392886616754091, 1)]
    (by decide) (by decide) (by decide)
    (by simp [Nat.prime_two, prime_3, prime_1109, prime_2177350037, prime_1221612077499287991310390083076993956861758558049811, prime_31662224785453444899816114845816420422392886616754091]) (by decide) (by decide)

theorem linearPerfect83 : LinearPerfect 8 3 (2^104 * (2^105 + 77)) :=
  linearPerfect83_of_prime fun _ hd => (Nat.dvd_prime prime83).mp hd

theorem linearPerfect56 : LinearPerfect 5 6 (2^390 * (2^391 + 935)) :=
  linearPerfect56_of_prime fun _ hd => (Nat.dvd_prime prime56).mp hd

theorem linearPerfect21 : LinearPerfect 2 1 (2^142 * (2^143 + 141)) :=
  linearPerfect21_of_prime fun _ hd => (Nat.dvd_prime prime21).mp hd

theorem linearPerfect21_eight : LinearPerfect 2 1 8 := by
  refine ⟨by decide, [1,2,4,8], by decide, ?_, by decide⟩
  intro d
  by_cases h : d < 9
  · exact (show ∀ x : Fin 9, x.val ∈ [1,2,4,8] ↔ x.val ∣ 8 by decide) ⟨d,h⟩
  · constructor
    · intro hd
      simp at hd
      omega
    · intro hd
      have := Nat.le_of_dvd (by decide : 0 < 8) hd
      omega

theorem two_linearPerfect21 :
    ∃ m₁ m₂, m₁ < m₂ ∧ LinearPerfect 2 1 m₁ ∧ LinearPerfect 2 1 m₂ :=
  ⟨8, _, by decide, linearPerfect21_eight, linearPerfect21⟩

end FrontierMath.A398713
