import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.GCD.Basic

namespace FrontierMath.OeisA400888

/-- A pair of consecutive Stern numbers, starting at index zero. -/
def sternPair (n : Nat) : Nat × Nat :=
  if _h : n = 0 then (0, 1)
  else
    let p := sternPair (n / 2)
    if n % 2 = 0 then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

theorem sternPair_even (n : Nat) :
    sternPair (2 * n) = ((sternPair n).1, (sternPair n).1 + (sternPair n).2) := by
  by_cases h : n = 0
  · subst n
    have hz : sternPair 0 = (0, 1) := by rw [sternPair]; simp
    simp [hz]
  · conv_lhs => rw [sternPair]
    simp only [dif_neg (by omega : 2 * n ≠ 0), show 2 * n / 2 = n by omega,
      show 2 * n % 2 = 0 by omega, if_true]

theorem sternPair_odd (n : Nat) :
    sternPair (2 * n + 1) = ((sternPair n).1 + (sternPair n).2, (sternPair n).2) := by
  conv_lhs => rw [sternPair]
  simp only [dif_neg (by omega : 2 * n + 1 ≠ 0), show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 ≠ 0 by omega, if_false]

theorem sternPair_consecutive (n : Nat) : (sternPair n).2 = (sternPair (n + 1)).1 := by
  refine Nat.strongRecOn n ?_
  intro n ih
  by_cases h : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn, sternPair_even]
    have hn' : n + 1 = 2 * (n / 2) + 1 := by omega
    rw [hn', sternPair_odd]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn, sternPair_odd]
    have hn' : n + 1 = 2 * (n / 2 + 1) := by omega
    rw [hn', sternPair_even]
    exact ih (n / 2) (by omega)

private def constructionSeed : Nat → Nat
  | 0 => 14
  | t + 1 => 2 * constructionSeed t + 1

/-- Column index for the four constant runs. -/
def specialIndex (t : Nat) : Nat := 2 * constructionSeed t

theorem specialIndex_formula (t : Nat) : specialIndex t = 30 * 2 ^ t - 2 := by
  have h : constructionSeed t + 1 = 15 * 2 ^ t := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [constructionSeed, pow_succ]
      omega
  unfold specialIndex
  omega

private theorem seed_pair (t : Nat) : sternPair (constructionSeed t) = (4 * t + 3, 4) := by
  induction t with
  | zero =>
    simp only [constructionSeed, mul_zero, zero_add]
    change sternPair (2 * (2 * (2 * (2 * 0 + 1) + 1) + 1)) = _
    simp only [sternPair_even, sternPair_odd]
    have hz : sternPair 0 = (0, 1) := by rw [sternPair]; simp
    rw [hz]
    decide
  | succ t ih =>
    rw [constructionSeed, sternPair_odd, ih]
    apply Prod.ext
    · change 4*t+3+4 = 4*(t+1)+3
      omega
    · rfl

theorem special_sternPair (t : Nat) :
    sternPair (specialIndex t) = (4 * (t + 2) - 5, 4 * (t + 2) - 1) := by
  rw [specialIndex, sternPair_even, seed_pair]
  apply Prod.ext
  · change 4*t+3 = 4*(t+2)-5
    omega
  · change 4*t+3+4 = 4*(t+2)-1
    omega

/-- Digit in the published A000361 modular coding, read top to bottom. -/
def columnDigit (p q j : Nat) : Nat :=
  ((((j : Int) * p - 1) % q + 1 - p) % 2).toNat

/-- The top-to-bottom column word of A000361, using its modular formula. -/
def columnWord (n : Nat) : List Nat :=
  let pq := sternPair n
  (List.range pq.2).map (columnDigit pq.1 pq.2)

private theorem columnDigit_block (s b u : Nat) (hs : 2 ≤ s) (hb : b < 4)
    (hu : u < s) (hj : b * s + u < 4 * s - 1) :
    columnDigit (4 * s - 5) (4 * s - 1) (b * s + u) = b % 2 := by
  have ht : 4 * (u : Int) + (b : Int) + 1 ≤ 4 * (s : Int) - 1 := by
    interval_cases b <;> omega
  have hP : ((4 * s - 5 : Nat) : Int) = 4 * (s : Int) - 5 := by omega
  have hQ : ((4 * s - 1 : Nat) : Int) = 4 * (s : Int) - 1 := by omega
  rw [columnDigit, hP, hQ]
  push_cast
  have he : (((b : Int) * s + u) * (4 * (s : Int) - 5) - 1) =
      (4 * (s : Int) - 1 - (4 * (u : Int) + b + 1)) +
        (4 * (s : Int) - 1) * ((b : Int) * s + u - b - 1) := by ring
  have hrem : (4*(s:Int)-1-(4*(u:Int)+b+1)) % (4*(s:Int)-1) =
      4*(s:Int)-1-(4*(u:Int)+b+1) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [he, Int.add_mul_emod_self_left, hrem]
  interval_cases b <;> omega

private theorem map_block (s b len : Nat) (hs : 2 ≤ s) (hb : b < 4)
    (hlen : len ≤ s) (hfinish : b * s + len ≤ 4 * s - 1) :
    (List.range' (b * s) len).map (columnDigit (4*s-5) (4*s-1)) =
      List.replicate len (b % 2) := by
  calc
    _ = (List.range' (b * s) len).map (fun _ => b % 2) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨u, hu, rfl⟩ := List.mem_range'.mp hj
      simp only [Nat.one_mul]
      exact columnDigit_block s b u hs hb (by omega) (by omega)
    _ = _ := by rw [List.map_const', List.length_range']

theorem special_columnWord (t : Nat) :
    columnWord (specialIndex t) =
      List.replicate (t + 2) 0 ++ List.replicate (t + 2) 1 ++
        List.replicate (t + 2) 0 ++ List.replicate (t + 1) 1 := by
  let s := t + 2
  change columnWord (specialIndex t) = List.replicate s 0 ++ List.replicate s 1 ++
    List.replicate s 0 ++ List.replicate (t + 1) 1
  have hs : 2 ≤ s := by simp [s]
  have hlen : t + 1 = s - 1 := by omega
  have hr : List.range (4 * s - 1) =
      List.range' 0 s ++ List.range' (1*s) s ++ List.range' (2*s) s ++
        List.range' (3*s) (s-1) := by
    rw [List.range_eq_range']
    have h2 : 0 + s = 1*s := by omega
    have h3 : 0 + (s+s) = 2*s := by omega
    have h4 : 0 + (s+s+s) = 3*s := by omega
    have r2 : List.range' 0 s ++ List.range' (1*s) s = List.range' 0 (s+s) :=
      h2 ▸ List.range'_append_1
    have r3 : List.range' 0 (s+s) ++ List.range' (2*s) s = List.range' 0 (s+s+s) :=
      h3 ▸ List.range'_append_1
    have r4 : List.range' 0 (s+s+s) ++ List.range' (3*s) (s-1) =
        List.range' 0 (s+s+s+(s-1)) :=
      h4 ▸ List.range'_append_1
    calc
      _ = List.range' 0 (s+s+s+(s-1)) := congrArg (List.range' 0) (by omega)
      _ = _ := by rw [r2,r3,r4]
  simp only [columnWord, special_sternPair, show t + 2 = s by rfl, hr, List.map_append]
  rw [← Nat.zero_mul s]
  rw [map_block s 0 s hs (by decide) (by omega) (by omega),
    map_block s 1 s hs (by decide) (by omega) (by omega),
    map_block s 2 s hs (by decide) (by omega) (by omega),
    map_block s 3 (s-1) hs (by decide) (by omega) (by omega), hlen]
  simp

private def readDigit (pq : Nat × Nat) (digit : Nat) : Nat × Nat :=
  if digit = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)

private theorem read_zeros (n p q : Nat) :
    (List.replicate n 0).foldl readDigit (p,q) = (p,q+n*p) := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, readDigit, Nat.zero_ne_one,
      if_false]
    rw [ih]
    apply Prod.ext
    · rfl
    · change p+q+n*p = q+(n+1)*p
      ring

private theorem read_ones (n p q : Nat) :
    (List.replicate n 1).foldl readDigit (p,q) = (p+n*q,q) := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, readDigit, if_true]
    rw [ih]
    apply Prod.ext
    · change p+q+n*q = p+(n+1)*q
      ring
    · rfl

/-- Integer gcd of the two coordinates corrected by the column's digit counts. -/
def value (n : Nat) : Nat :=
  let word := columnWord n
  let pq := word.foldl readDigit (1,1)
  Int.gcd ((pq.1 : Int) - (word.count 0 : Int)) ((pq.2 : Int) + (word.count 1 : Int))

theorem family_gcd (t : Nat) : value (specialIndex t) = (t+2) * Nat.gcd t 10 := by
  let A := t^3 + 6*t^2 + 14*t + 10
  let B := t^2 + 5*t + 10
  have hA : A + t = (t+1)*B := by dsimp [A,B]; ring
  have hB : B = 10 + (t+5)*t := by dsimp [B]; ring
  simp only [value, special_columnWord, List.foldl_append, read_zeros,
    read_ones, List.count_append, List.count_replicate]
  simp only [show (0 == 0) = true by decide, show (1 == 1) = true by decide,
    show (0 == 1) = false by decide, show (1 == 0) = false by decide,
    Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero]
  have hp : (((1 + (t+2)*(1+(t+2)*1)) +
      (t+1)*(1+(t+2)*1+(t+2)*(1+(t+2)*(1+(t+2)*1))) : Nat) : Int)
      - ((t+2+(t+2) : Nat) : Int) = (((t+2)*A : Nat) : Int) := by
    push_cast
    dsimp [A]
    ring
  have hq : ((1+(t+2)*1+(t+2)*(1+(t+2)*(1+(t+2)*1)) : Nat) : Int)
      + ((t+2+(t+1) : Nat) : Int) = (((t+2)*B : Nat) : Int) := by
    push_cast
    dsimp [B]
    ring
  rw [hp,hq]
  change Nat.gcd ((t+2)*A) ((t+2)*B) = _
  rw [Nat.gcd_mul_left]
  congr 1
  have hab : Nat.gcd A B = Nat.gcd t B := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right A B)
      have hc := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right A B) (t+1)
      rw [← hA] at hc
      exact (Nat.dvd_add_iff_right (m := A) (n := t) (Nat.gcd_dvd_left A B)).mpr hc
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right t B)
      have hc := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right t B) (t+1)
      rw [← hA] at hc
      exact (Nat.dvd_add_iff_left (m := A) (n := t) (Nat.gcd_dvd_left t B)).mpr hc
  rw [hab,hB,Nat.gcd_add_mul_right_right]

/-- Every odd target at least three outside residue two modulo five occurs. -/
theorem odd_values (s : Nat) (hs : 2 ≤ s) (hodd : s % 2 = 1) (hfive : s % 5 ≠ 2) :
    ∃ n, value n = s := by
  let t := s - 2
  have ht : t + 2 = s := by omega
  have hmod : (t % 10).gcd 10 = 1 := by
    have hbound := Nat.mod_lt t (show 0 < 10 by decide)
    have htodd : t % 10 % 2 = 1 := by omega
    have htfive : t % 10 % 5 ≠ 0 := by omega
    interval_cases h : t % 10 <;> first | decide | omega
  have hgcd : t.gcd 10 = 1 := by rw [Nat.gcd_comm t 10, Nat.gcd_rec 10 t]; exact hmod
  exact ⟨specialIndex t, by rw [family_gcd, hgcd, mul_one, ht]⟩

end FrontierMath.OeisA400888
