import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Mixed-support arithmetic for Kallat's integer fixed-divisor question,
arXiv:2610.15849, Remark 36, and OEIS A398564. -/
namespace FrontierMath.A398564
open Finset

private lemma two_factors {u v m : ℕ} (hu : 0 < u) (hv : u < v) (hm : v ≤ m) :
    u*v ∣ m.factorial := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  apply dvd_trans _ (Nat.factorial_dvd_factorial hm)
  rw [Nat.factorial_succ, Nat.mul_comm u]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hu (by omega))

private lemma composite_dvd {d : ℕ} (h : 2 ≤ d) (hc : ¬Nat.Prime d) (h4 : d ≠ 4) :
    d ∣ (d-1).factorial := by
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq h).mp hc
  have ha0 : 0 < a := by by_contra hh; have := Nat.eq_zero_of_not_pos hh; simp_all
  have hb0 : 0 < b := by by_contra hh; have := Nat.eq_zero_of_not_pos hh; simp_all
  by_cases lt : a < b
  · rw [← hab]; exact two_factors ha0 lt (by omega)
  by_cases gt : b < a
  · have hh := two_factors hb0 gt (show a≤d-1 by omega)
    rwa [Nat.mul_comm b,hab] at hh
  have he : a=b := by omega
  subst b
  have ha3 : 3 ≤ a := by
    by_contra hh
    have hor : a=1 ∨ a=2 := by omega
    rcases hor with rfl|rfl <;> omega
  have h2a : 2*a ≤ d-1 := by
    have hm := Nat.mul_le_mul_right a ha3
    omega
  have hd := two_factors ha0 (show a<2*a by omega) h2a
  apply dvd_trans _ hd
  exact ⟨2,by rw [←hab]; ring⟩

private lemma index_dvd (n i : ℕ) (hn : 0<n) (hi : 0<i) :
    n ∣ i * n.choose i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ⟨s.choose r,by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq s r).symm⟩

/-- Away from equal prime supports and (4,4), the support coefficient is
already divisible by nk. Here F is any multiple of the factorial of the
larger support, as guaranteed for each mixed-cycle coefficient by the free
action of the permutations of that color. -/
theorem support_divisible {n k i j F : ℕ} (hn : 0<n) (hk : 0<k)
    (hi : 0<i) (hij : i ≤ j) (hF : j.factorial ∣ F)
    (regular : i ≠ j ∨ (¬Nat.Prime i ∧ i≠4)) :
    n*k ∣ n.choose i * k.choose j * F := by
  have hm : i ∣ (j-1).factorial := by
    by_cases h : i=j
    · subst j
      by_cases h1 : i=1
      · simp [h1]
      · have hc := regular.resolve_left (not_not_intro rfl)
        exact composite_dvd (by omega) hc.1 hc.2
    · exact Nat.dvd_factorial hi (by omega)
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := hF
  have hfac : j.factorial = j*(i*u) := by
    rw [←hu]
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    simp [Nat.factorial_succ]
  obtain ⟨c,hc⟩ := index_dvd n i hn hi
  obtain ⟨d,hd⟩ := index_dvd k j hk (by omega)
  use c*d*u*v
  calc
    _ = (i*n.choose i)*(j*k.choose j)*u*v := by rw [hv,hfac]; ring
    _ = _ := by rw [hc,hd]; ring

/-- Weight sum for permutations on i and j labels all of whose cycles meet
both colors, using the cycle containing one distinguished first-color label. -/
def mixed (w : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,j => if j=0 then 1 else 0
  | _+1,0 => 0
  | i+1,j+1 => ∑ x ∈ Finset.range (i+1), ∑ y ∈ Finset.range (j+1),
      ((i.choose x * (j+1).choose (y+1) * (x+y+1).factorial : ℕ) : ℤ) *
        w (x+y+2) * mixed w (i-x) (j-y)
termination_by i _j => i
decreasing_by omega

/-- The factorial for the second color divides every mixed weight sum, for
all integer choices of weights. The induction removes the distinguished
cycle and supplies the same divisibility as the free conjugation action. -/
theorem factorial_dvd_mixed (w : ℕ → ℤ) (i j : ℕ) :
    (j.factorial : ℤ) ∣ mixed w i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero =>
      cases j <;> simp [mixed]
    | succ i =>
      cases j with
      | zero => simp [mixed]
      | succ j =>
        rw [mixed]
        apply Finset.dvd_sum
        intro x hx
        apply Finset.dvd_sum
        intro y hy
        have yle : y+1 ≤ j+1 := by have := Finset.mem_range.mp hy; omega
        obtain ⟨d,hd⟩ := ih (i-x) (by omega) (j-y)
        obtain ⟨v,hv⟩ := Nat.factorial_dvd_factorial (show y+1 ≤ x+y+1 by omega)
        have hf := Nat.choose_mul_factorial_mul_factorial yle
        rw [show j+1-(y+1)=j-y by omega] at hf
        use (i.choose x : ℤ) * v * w (x+y+2) * d
        rw [hd,hv,← hf]
        push_cast
        ring

/-- All mixed supports outside the two exceptional forms vanish modulo nk,
directly for the mixed permutation polynomial at arbitrary integer weights. -/
theorem regular_mixed_term (w : ℕ → ℤ) {n k i j : ℕ} (hn : 0<n) (hk : 0<k)
    (hi : 0<i) (hij : i ≤ j) (regular : i ≠ j ∨ (¬Nat.Prime i ∧ i≠4)) :
    ((n*k : ℕ) : ℤ) ∣ (n.choose i : ℤ) * k.choose j * mixed w i j := by
  obtain ⟨q,hq⟩ := factorial_dvd_mixed w i j
  obtain ⟨z,hz⟩ := support_divisible hn hk hi hij (dvd_refl j.factorial) regular
  use (z : ℤ)*q
  rw [hq,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,hz]
  push_cast
  ring

theorem mixed_two (w : ℕ → ℤ) : mixed w 2 2 = 2*w 2^2+6*w 4 := by
  simp [mixed, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

set_option maxHeartbeats 2000000 in
theorem mixed_four (w : ℕ → ℤ) : mixed w 4 4 = 24*w 2^4+432*w 2^2*w 4+
    576*w 2*w 3^2+1920*w 2*w 6+2304*w 3*w 5+1224*w 4^2+5040*w 8 := by
  simp [mixed, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

/-- The two normalized mixed polynomials induce the same parity function. -/
theorem mixed_normalized_parity (w : ℕ → ℤ) :
    (mixed w 2 2 / 2) % 2 = (w 2+w 4)%2 ∧ (mixed w 4 4 / 8)%2 = (w 2+w 4)%2 := by
  rw [mixed_two,mixed_four]
  have h2 : 2*w 2^2+6*w 4 = 2*(w 2^2+3*w 4) := by ring
  have h4 : 24*w 2^4+432*w 2^2*w 4+576*w 2*w 3^2+1920*w 2*w 6+
      2304*w 3*w 5+1224*w 4^2+5040*w 8 =
      8*(3*w 2^4+54*w 2^2*w 4+72*w 2*w 3^2+240*w 2*w 6+
        288*w 3*w 5+153*w 4^2+630*w 8) := by ring
  rw [h2,h4]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0),
    Int.mul_ediv_cancel_left _ (by decide : (8:ℤ)≠0)]
  have hpow (z : ℤ) : z^2 % 2 = z % 2 ∧ z^4 % 2 = z % 2 := by
    have hz : z%2=0 ∨ z%2=1 := by omega
    have h2z : z^2%2 = z%2 := by
      rw [pow_two, Int.mul_emod]
      rcases hz with hh|hh <;> simp [hh]
    refine ⟨h2z,?_⟩
    rw [show z^4=z^2*z^2 by ring,Int.mul_emod,h2z]
    rcases hz with hh|hh <;> simp [hh]
  obtain ⟨h22,h24⟩ := hpow (w 2)
  obtain ⟨h42,_⟩ := hpow (w 4)
  simp only [Int.mul_assoc] at *
  omega

end FrontierMath.A398564
