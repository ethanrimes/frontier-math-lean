import Std
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Grind

/-! Infinitely many terms of Patrick Kitabgi's OEIS A399610 with two
composite neighbors. All quantities in the construction are natural numbers. -/

namespace FrontierMath.A399610

def GreatestProperDivisor (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ d ∣ n ∧ ∀ e, e < n → e ∣ n → e ≤ d

def IsTerm (k : Nat) : Prop :=
  ∃ a b c x y : Nat, GreatestProperDivisor (k-1) a ∧
    GreatestProperDivisor k b ∧ GreatestProperDivisor (k+1) c ∧
    a+b = x*x ∧ b+c = y*y

def Composite (n : Nat) : Prop := ∃ u v : Nat, 1 < u ∧ 1 < v ∧ n = u*v

private theorem largest_of_least_cofactor {p d n : Nat}
    (hp : 1 < p) (hd : 0 < d) (h : n = p*d)
    (hsmall : ∀ q, 1 < q → q ∣ n → p ≤ q) : GreatestProperDivisor n d := by
  refine ⟨hd, ?_, ⟨p, by rw [h,Nat.mul_comm]⟩, ?_⟩
  · simpa [h] using Nat.mul_lt_mul_of_pos_right hp hd
  · rintro e he ⟨q,hq⟩
    have hq1 : 1 < q := by
      cases q with
      | zero => simp [hq] at he
      | succ q =>
        cases q with
        | zero => simp [hq] at he
        | succ => omega
    have hpd := hsmall q hq1 ⟨e, by rw [hq,Nat.mul_comm]⟩
    have hle := Nat.mul_le_mul_right e hpd
    rw [←Nat.mul_comm e q, ←hq, h] at hle
    exact Nat.le_of_mul_le_mul_left hle (by omega)

private theorem largest_left (j : Nat) :
    GreatestProperDivisor (210*j+5) (42*j+1) := by
  apply largest_of_least_cofactor (p := 5) (by decide) (by omega) (by omega)
  rintro q hq ⟨s, hs⟩
  by_cases h : q ≥ 5
  · exact h
  · have hh : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hh with rfl | rfl | rfl <;> omega

private theorem largest_center (j : Nat) :
    GreatestProperDivisor (210*j+6) (105*j+3) :=
  largest_of_least_cofactor (p := 2) (by decide) (by omega) (by omega)
    (fun _ h _ => h)

private theorem largest_right (j : Nat) :
    GreatestProperDivisor (210*j+7) (30*j+1) := by
  apply largest_of_least_cofactor (p := 7) (by decide) (by omega) (by omega)
  rintro q hq ⟨s, hs⟩
  by_cases h : q ≥ 7
  · exact h
  · have hh : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> omega

structure State where
  j : Nat
  x : Nat
  y : Nat

def State.next (s : State) : State :=
  ⟨5374978561*s.j + 38154976*(s.x*s.y) + 152758272,
   51841*s.x + 54096*s.y, 49680*s.x + 51841*s.y⟩

def State.Valid (s : State) : Prop := s.x*s.x = 147*s.j+4 ∧ s.y*s.y = 135*s.j+4

private theorem valid_next (s : State) (hs : s.Valid) : s.next.Valid := by
  obtain ⟨hx,hy⟩ := hs
  simp only [State.Valid, State.next]
  constructor
  · calc
      _ = (51841*51841)*(s.x*s.x) + (2*51841*54096)*(s.x*s.y) +
          (54096*54096)*(s.y*s.y) := by grind
      _ = _ := by rw [hx,hy]; omega
  · calc
      _ = (49680*49680)*(s.x*s.x) + (2*49680*51841)*(s.x*s.y) +
          (51841*51841)*(s.y*s.y) := by grind
      _ = _ := by rw [hx,hy]; omega

def orbit : Nat → State
  | 0 => ⟨0,2,2⟩
  | i+1 => (orbit i).next

theorem orbit_valid (i : Nat) : (orbit i).Valid := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih => exact valid_next _ ih

private theorem orbit_growth (i : Nat) : i ≤ (orbit i).j := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [orbit, State.next]
    omega

private theorem term_of_valid {s : State} (hs : s.Valid) : IsTerm (210*s.j+6) := by
  obtain ⟨hx,hy⟩ := hs
  refine ⟨42*s.j+1,105*s.j+3,30*s.j+1,s.x,s.y,?_,largest_center _,?_,by omega,by omega⟩
  · rw [show 210*s.j+6-1 = 210*s.j+5 by omega]
    exact largest_left _
  · exact largest_right _

/-- For every bound there is a larger sequence term, with both adjacent
integers composite. -/
theorem unbounded_composite_neighbors (B : Nat) :
    ∃ k, B < k ∧ IsTerm k ∧ Composite (k-1) ∧ Composite (k+1) := by
  let s := orbit (B+1)
  have hj : B+1 ≤ s.j := orbit_growth _
  refine ⟨210*s.j+6, by omega, term_of_valid (orbit_valid _), ?_, ?_⟩
  · exact ⟨5,42*s.j+1,by decide,by omega,by omega⟩
  · exact ⟨7,30*s.j+1,by decide,by omega,by omega⟩

theorem explicit_term : IsTerm 64129416966 ∧ Composite (64129416966-1) ∧
    Composite (64129416966+1) := by
  refine ⟨term_of_valid (orbit_valid 1), ?_, ?_⟩
  · exact ⟨5,12825883393,by decide,by decide,by decide⟩
  · exact ⟨7,9161345281,by decide,by decide,by decide⟩

end FrontierMath.A399610
