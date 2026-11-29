import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FrontierMath.OeisA081009

private def U (k : ℕ) := Nat.fib (2*k+2)
private def V (k : ℕ) := Nat.fib (2*k+1)

private theorem fib_step (k : ℕ) :
    U (k+1)=2*U k+V k ∧ V (k+1)=U k+V k := by
  have a := Nat.fib_add_two (n := 2*k+1)
  have b := Nat.fib_add_two (n := 2*k+2)
  simp only [U,V]
  rw [show 2*(k+1)+2 = 2*k+2+2 by omega, show 2*(k+1)+1 = 2*k+1+2 by omega]
  change Nat.fib (2*k+3) = Nat.fib (2*k+1) + Nat.fib (2*k+2) at a
  change Nat.fib (2*k+4) = Nat.fib (2*k+2) + Nat.fib (2*k+3) at b
  change Nat.fib (2*k+4) = 2 * Nat.fib (2*k+2) + Nat.fib (2*k+1) ∧ Nat.fib (2*k+3) = Nat.fib (2*k+2) + Nat.fib (2*k+1)
  omega

private theorem fib_pair (k : ℕ) :
    0 < V k ∧ V k ≤ U k ∧ U k ^ 2 + 1 = U k * V k + V k ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨vpos,vu,eq⟩ := ih
    rw [(fib_step k).1, (fib_step k).2]
    refine ⟨by omega,by omega,?_⟩
    nlinarith only [eq]

/-- Two inverse Fibonacci steps take (u,v) to (u−v,2v−u). -/
private theorem descent (u v : ℕ) (hv : 0<v) (hvu : v≤u)
    (eq : u^2+1 = u*v+v^2) : ∃ k, u=U k ∧ v=V k := by
  by_cases huv : u=v
  · subst u
    have vv : v=1 := by
      by_contra! h
      have hh := Nat.mul_self_le_mul_self (by omega : 2≤v)
      nlinarith only [eq,hh]
    exact ⟨0,by simpa [U] using vv,by simpa [V] using vv⟩
  have hupper : u < 2*v := by
    by_contra! h
    have ha := Nat.mul_le_mul_left u h
    have hb := Nat.mul_le_mul_left v hvu
    nlinarith only [eq,ha,hb]
  have vbig : 2≤v := by omega
  have hbalance : 3*v ≤ 2*u := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < 2*u+v)
    have h4 := Nat.mul_self_le_mul_self vbig
    nlinarith only [eq,hh,h4]
  let a := u-v
  let b := 2*v-u
  have hb : 0<b := by dsimp [b]; omega
  have hba : b≤a := by dsimp [a,b]; omega
  have hu' : u=2*a+b := by dsimp [a,b]; omega
  have hv' : v=a+b := by dsimp [a,b]; omega
  have heq : a^2+1=a*b+b^2 := by
    rw [hu',hv'] at eq
    nlinarith only [eq]
  have hdec : a<u := by dsimp [a]; omega
  obtain ⟨k,hk,hl⟩ := descent a b hb hba heq
  exact ⟨k+1,by rw [(fib_step k).1,←hk,←hl,←hu'],by rw [(fib_step k).2,←hk,←hl,←hv']⟩
termination_by u

private theorem sum_squares (k : ℕ) : U k ^ 2 + V k ^ 2 = Nat.fib (4*k+3) := by
  simpa [U,V,show 2*(2*k+1)+1=4*k+3 by omega] using (Nat.fib_two_mul_add_one (2*k+1)).symm

private theorem coprime_xy {x y : ℕ} (he : (x-y+1)^2=x*y) : Nat.Coprime x y := by
  by_contra hn
  obtain ⟨p,hp,hx,hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd : p ∣ x-y := Nat.dvd_sub hx hy
  have ha : p ∣ x-y+1 := hp.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left hx y)
  have hone : p ∣ 1 := (Nat.dvd_add_iff_right hd).2 ha
  exact hp.not_dvd_one hone

/-- The numerical ties between the two binomial products occur exactly at
one plus the corresponding OEIS A081009 term. -/
theorem tie_iff_fibonacci (q : ℕ) :
    (∃ y : ℕ, 0<y ∧ 2*y≤q ∧ (q-2*y+1)^2=y*(q-y)) ↔ ∃ k, q=Nat.fib (4*k+3) := by
  constructor
  · rintro ⟨y,hy,hq,he⟩
    let x := q-y
    have hxy : y≤x := by dsimp [x]; omega
    have hq' : q=x+y := by dsimp [x]; omega
    have hd : q-2*y=x-y := by dsimp [x]; omega
    have hEq : (x-y+1)^2=x*y := by
      rw [← hd,Nat.mul_comm x y]
      exact he
    have hc := coprime_xy hEq
    have hu' : IsUnit (gcd x y) := Nat.isUnit_iff.mpr hc
    have hv' : IsUnit (gcd y x) := Nat.isUnit_iff.mpr hc.symm
    obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow hu' hEq.symm
    obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow hv' ((Nat.mul_comm y x).trans hEq.symm)
    have huv : v≤u := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1
      simpa [← hu,← hv] using hxy
    have hvpos : 0<v := by by_contra! h; simp [show v=0 by omega] at hv; omega
    have heq : x-y+1=u*v := by
      apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      change (x-y+1)^2 = (u*v)^2
      rw [hEq,Nat.mul_pow,←hu,←hv]
    have hP : u^2+1=u*v+v^2 := by omega
    obtain ⟨k,hk,hl⟩ := descent u v hvpos huv hP
    exact ⟨k, by rw [hq',hu,hv,hk,hl,sum_squares]⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨hp,hvu,he⟩ := fib_pair k
    have hn := Nat.pow_le_pow_left hvu 2
    rw [← sum_squares]
    refine ⟨V k ^ 2,Nat.pow_pos hp,by omega,?_⟩
    have h₁ : U k^2+V k^2-2*V k^2+1=U k*V k := by omega
    have h₂ : U k^2+V k^2-V k^2=U k^2 := by omega
    rw [h₁,h₂,Nat.mul_pow,Nat.mul_comm]

end FrontierMath.OeisA081009
