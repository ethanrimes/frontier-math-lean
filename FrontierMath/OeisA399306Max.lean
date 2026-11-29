import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Balancing and maximizing the binomial product in OEIS A094350.
The balancing step is the fixed-sum argument used by Ronald Greenberg
(arXiv:cs/0301030, Lemmas 5–8). -/
namespace FrontierMath.A399306

def score (n a b : ℕ) : ℕ := (n-b).choose a * (n-a).choose b

def NonSquareMaximum (n : ℕ) : Prop :=
  ∃ a b, a+b ≤ n ∧ (∀ i k, i+k ≤ n → score n i k ≤ score n a b) ∧
    ¬ ∃ s : ℕ, score n a b = s^2

private theorem symmetry (n a b : ℕ) : score n a b = score n b a := Nat.mul_comm ..

private def bin (h i : ℕ) := (h+i).choose i

private lemma bin_step (h i : ℕ) : bin h (i+1)*(i+1) = (h+i+1)*bin h i := by
  simpa [bin,Nat.add_assoc] using (Nat.add_one_mul_choose_eq (h+i) i).symm

private lemma balance_step (h i k : ℕ) (hi : i ≤ k) :
    bin h i * bin h (k+1) ≤ bin h (i+1) * bin h k := by
  have hr : (h+k+1)*(i+1) ≤ (h+i+1)*(k+1) := by
    nlinarith only [Nat.mul_le_mul_left h hi]
  apply Nat.le_of_mul_le_mul_right (c := (i+1)*(k+1)) _ (Nat.mul_pos (by omega) (by omega))
  calc
    bin h i * bin h (k+1) * ((i+1)*(k+1)) =
      bin h i * (bin h (k+1)*(k+1)) * (i+1) := by ring
    _ = (bin h i * bin h k) * ((h+k+1)*(i+1)) := by rw [bin_step]; ring
    _ ≤ (bin h i * bin h k) * ((h+i+1)*(k+1)) := Nat.mul_le_mul_left _ hr
    _ = bin h (i+1) * bin h k * ((i+1)*(k+1)) := by
      calc
        _ = ((h+i+1)*bin h i) * bin h k * (k+1) := by ring
        _ = _ := by rw [← bin_step]; ring

private def walk (n t : ℕ) := score n (t/2) ((t+1)/2)

private lemma balance_ordered (n a b : ℕ) (hab : a ≤ b) (h : a+b ≤ n) :
    score n a b ≤ walk n (a+b) := by
  by_cases hclose : b ≤ a+1
  · have h1 : (a+b)/2 = a := by omega
    have h2 : (a+b+1)/2 = b := by omega
    simp [walk,h1,h2]
  · have hb : b-1+1=b := by omega
    have h₁ := balance_step (n-(a+b)) a (b-1) (by omega)
    unfold bin at h₁
    rw [hb] at h₁
    have he₁ : n-(a+b)+a = n-b := by omega
    have he₂ : n-(a+b)+b = n-a := by omega
    have he₃ : n-(a+b)+(a+1) = n-(b-1) := by omega
    have he₄ : n-(a+b)+(b-1) = n-(a+1) := by omega
    rw [he₁,he₂,he₃,he₄] at h₁
    have hind := balance_ordered n (a+1) (b-1) (by omega) (by omega)
    rw [show a+1+(b-1)=a+b by omega] at hind
    exact h₁.trans hind
termination_by b-a

private lemma balance (n a b : ℕ) (h : a+b ≤ n) : score n a b ≤ walk n (a+b) := by
  by_cases hab : a ≤ b
  · exact balance_ordered n a b hab h
  · rw [symmetry,Nat.add_comm a b]
    exact balance_ordered n b a (by omega) (by omega)

private def denom (n i : ℕ) := (n-i)*(i+1)

private lemma score_step (n a b : ℕ) (h : a+b < n) :
    score n a (b+1)*denom n b = score n a b*(n-(a+b))^2 := by
  let l := n-(b+1)
  have hl : n-b = l+1 := by dsimp [l]; omega
  have h1 := Nat.choose_mul_succ_eq l a
  have h2 := Nat.choose_succ_right_eq (n-a) b
  have e1 : l+1-a = n-(a+b) := by dsimp [l]; omega
  have e2 : n-a-b = n-(a+b) := by omega
  rw [e1] at h1
  rw [e2] at h2
  unfold score denom
  rw [hl]
  change l.choose a * (n-a).choose (b+1) * ((l+1)*(b+1)) = _
  calc
    _ = (l.choose a*(l+1))*((n-a).choose (b+1)*(b+1)) := by ring
    _ = _ := by rw [h1,h2]; ring

private lemma walk_step (n t : ℕ) (h : t < n) :
    walk n (t+1)*denom n (t/2) = walk n t*(n-t)^2 := by
  let i := t/2
  have he : t=i+i ∨ t=i+i+1 := by dsimp [i]; omega
  rcases he with he|he
  · have h1 : (t+1)/2=i := by omega
    have h2 : (t+1+1)/2=i+1 := by omega
    simpa only [walk,h1,h2,←he] using score_step n i i (by omega)
  · have h1 : (t+1)/2=i+1 := by omega
    have h2 : (t+1+1)/2=i+1 := by omega
    have hh := score_step n (i+1) i (by omega)
    rw [symmetry n (i+1) i, show i+1+i=t by omega] at hh
    simpa only [walk,h1,h2] using hh

private lemma denom_mono (n i k : ℕ) (h : i ≤ k) (hk : 2*k ≤ n) :
    denom n i ≤ denom n k := by
  by_cases he : i=k
  · rw [he]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have ht : k+i+1 ≤ n := by omega
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ht
    unfold denom
    have h1 : n-i=k+1+l := by omega
    have h2 : n-k=i+1+l := by omega
    rw [h1,h2]
    nlinarith only [Nat.mul_le_mul_left l h]

private lemma chain {α : Type*} [Preorder α] (f : ℕ → α) {lo hi : ℕ} (h : lo ≤ hi)
    (step : ∀ t, lo ≤ t → t < hi → f t ≤ f (t+1)) : f lo ≤ f hi := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    subst lo
    exact le_rfl
  | succ hi ih =>
    by_cases he : lo = hi+1
    · rw [he]
    · exact (ih (by omega) (fun t ht hl => step t ht (by omega))).trans
        (step hi (by omega) (by omega))

private lemma den_pos (n t : ℕ) (h : t < n) : 0 < denom n (t/2) :=
  Nat.mul_pos (by omega) (by omega)

private lemma peak (n j : ℕ) (h : 2*j+1 ≤ n)
    (hl : (n-(2*j+1))^2 < denom n j)
    (hh : denom n j < (n-2*j)^2) (t : ℕ) (ht : t ≤ n) :
    walk n t ≤ walk n (2*j+1) := by
  by_cases hb : t ≤ 2*j+1
  · apply chain (walk n) hb
    intro s _ hs
    have hn : s < n := by omega
    have hden := denom_mono n (s/2) j (by omega) (by omega)
    have hsq := Nat.pow_le_pow_left (show n-2*j ≤ n-s by omega) 2
    have hm := Nat.mul_le_mul_left (walk n s) (hden.trans (hh.le.trans hsq))
    apply Nat.le_of_mul_le_mul_right _ (den_pos n s hn)
    rwa [walk_step n s hn]
  · apply chain (α := ℕᵒᵈ) (walk n) (by omega : 2*j+1 ≤ t)
    intro s hs hst
    change walk n (s+1) ≤ walk n s
    have hn : s < n := by omega
    have hden := denom_mono n j (s/2) (by omega) (by omega)
    have hsq := Nat.pow_le_pow_left (show n-s ≤ n-(2*j+1) by omega) 2
    have hm := Nat.mul_le_mul_left (walk n s) (hsq.trans (hl.le.trans hden))
    apply Nat.le_of_mul_le_mul_right _ (den_pos n s hn)
    rwa [walk_step n s hn]

private lemma not_square_at_peak (n j : ℕ) (hn : 2*j+1 ≤ n)
    (hl : (n-(2*j+1))^2 < denom n j) (hh : denom n j < (n-2*j)^2) :
    ¬ ∃ z : ℕ, score n j (j+1) = z^2 := by
  let c := (n-(j+1)).choose j
  let d := (n-j).choose (j+1)
  have cp : 0 < c := Nat.choose_pos (by omega)
  have cd : (n-j)*c = d*(j+1) := by
    have h := Nat.add_one_mul_choose_eq (n-(j+1)) j
    simpa only [show n-(j+1)+1=n-j by omega] using h
  rintro ⟨z,hz⟩
  change c*d=z^2 at hz
  have hsq : (z*(j+1))^2=c^2*denom n j := by
    unfold denom
    calc
      _ = (c*d)*(j+1)^2 := by rw [hz]; ring
      _ = c*(d*(j+1))*(j+1) := by ring
      _ = _ := by rw [← cd]; ring
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show c^2 ∣ (z*(j+1))^2 from ⟨denom n j,hsq⟩)
  rw [hw,Nat.mul_pow] at hsq
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos cp) hsq
  rw [←he] at hl hh
  have h1 : n-(2*j+1) < w := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : w ≤ n-(2*j+1)) 2
    omega
  have h2 : w < n-2*j := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : n-2*j ≤ w) 2
    omega
  omega

theorem nonSquareMaximum_of_gap (n y : ℕ) (hy : 0 < y) (h2 : 2*y ≤ n+1)
    (hlo : (n+1-2*y)^2 < y*(n+1-y))
    (hhi : y*(n+1-y) < (n+1-2*y+1)^2) : NonSquareMaximum n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have hn : 2*j+1 ≤ n := by omega
  have he1 : n+1-2*(j+1) = n-(2*j+1) := by omega
  have he2 : n+1-2*(j+1)+1 = n-2*j := by omega
  have hd : (j+1)*(n+1-(j+1)) = denom n j := by
    unfold denom; rw [Nat.mul_comm]; congr 1; omega
  rw [he1,hd] at hlo
  rw [he2,hd] at hhi
  refine ⟨j,j+1,by omega,?_,not_square_at_peak n j hn hlo hhi⟩
  intro a b hab
  have hh := (balance n a b hab).trans (peak n j hn hlo hhi (a+b) hab)
  simpa only [walk,show (2*j+1)/2=j by omega,show (2*j+1+1)/2=j+1 by omega] using hh

private lemma walk_even (n j : ℕ) : walk n (2*j) = ((n-j).choose j)^2 := by
  unfold walk score
  rw [show 2*j/2=j by omega,show (2*j+1)/2=j by omega,pow_two]

/-- A nonsquare maximum must strictly exceed the square entries immediately
before and after it in the balanced list. -/
theorem gap_of_nonSquareMaximum (n : ℕ) (hm : NonSquareMaximum n) :
    ∃ y, 0<y ∧ 2*y ≤ n+1 ∧ (n+1-2*y)^2 < y*(n+1-y) ∧
      y*(n+1-y) < (n+1-2*y+1)^2 := by
  obtain ⟨a,b,hab,hmax,hns⟩ := hm
  have hwalk (t : ℕ) (ht : t ≤ n) : walk n t ≤ score n a b :=
    hmax _ _ (by omega : t/2+(t+1)/2 ≤ n)
  have heq : walk n (a+b) = score n a b :=
    Nat.le_antisymm (hwalk _ hab) (balance n a b hab)
  let j := (a+b)/2
  have ho : a+b = 2*j+1 := by
    by_contra h
    have hev : a+b = 2*j := by dsimp [j] at *; omega
    exact hns ⟨_,heq.symm.trans (hev ▸ walk_even n j)⟩
  have hn : 2*j+1 ≤ n := by omega
  have hpeak : walk n (2*j+1) = score n a b := ho ▸ heq
  have hlt (k : ℕ) (hk : 2*k ≤ n) : walk n (2*k) < walk n (2*j+1) := by
    rw [hpeak]
    apply lt_of_le_of_ne (hwalk _ hk)
    exact fun e => hns ⟨_,e.symm.trans (walk_even n k)⟩
  have u : denom n j < (n-2*j)^2 := by
    by_contra hu
    have h := walk_step n (2*j) (by omega)
    rw [show 2*j/2=j by omega] at h
    have hc : 0 < denom n j := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.mul_le_mul_left (walk n (2*j)) (show (n-2*j)^2 ≤ denom n j by omega)
    rw [←h] at hle
    exact (Nat.not_le_of_lt (hlt j (by omega))) (Nat.le_of_mul_le_mul_right hle hc)
  have l : (n-(2*j+1))^2 < denom n j := by
    by_cases he : 2*j+1=n
    · rw [he,Nat.sub_self]; simpa [denom] using (Nat.mul_pos (by omega : 0<n-j) (by omega : 0<j+1))
    · by_contra hh
      have h := walk_step n (2*j+1) (by omega)
      rw [show (2*j+1)/2=j by omega] at h
      have hc : 0 < denom n j := Nat.mul_pos (by omega) (by omega)
      have hle := Nat.mul_le_mul_left (walk n (2*j+1)) (show denom n j ≤ (n-(2*j+1))^2 by omega)
      rw [← h] at hle
      have hl := Nat.le_of_mul_le_mul_right hle hc
      rw [show 2*j+1+1=2*(j+1) by omega] at hl
      exact (Nat.not_le_of_lt (hlt (j+1) (by omega))) hl
  refine ⟨j+1,by omega,by omega,?_,?_⟩
  · simpa only [show n+1-2*(j+1)=n-(2*j+1) by omega,
      show n+1-(j+1)=n-j by omega,denom,Nat.mul_comm (j+1)] using l
  · simpa only [show n+1-2*(j+1)+1=n-2*j by omega,
      show n+1-(j+1)=n-j by omega,denom,Nat.mul_comm (j+1)] using u

end FrontierMath.A399306
