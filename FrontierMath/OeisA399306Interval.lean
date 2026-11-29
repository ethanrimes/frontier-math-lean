import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

namespace FrontierMath.OeisA399306

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The quadratic expressions testing the two adjacent binomial maxima,
written using the displacement from the smaller root. -/
private theorem gap_identities {s : K} (hs : s^2=5) (q y : K) :
    let u := y-(5-s)/10*q
    y*(q-y)-(q-2*y)^2 = u*(s*q-5*u) ∧
    5*((q-2*y+1)^2-y*(q-y))-1 = (5*u-2)*(5*u-2-s*q) := by
  dsimp only
  have he := congrArg (fun z : K => z*q^2) hs
  change s^2*q^2 = 5*q^2 at he
  constructor <;> nlinarith only [he]

/-- An integer in the indicated short interval gives a strict local maximum. -/
theorem gap_of_interval {s : K} (hs : s^2=5) (hslo : 2<s) (hshi : s<3)
    {q y : ℕ} (hq : 2 ≤ q)
    (hlo : 0 < (y:K)-(5-s)/10*q)
    (hhi : 5*((y:K)-(5-s)/10*q) ≤ 2) :
    0 < y ∧ 2*y ≤ q ∧ (q-2*y)^2 < y*(q-y) ∧ y*(q-y) < (q-2*y+1)^2 := by
  have hq' : (2:K) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q:K) := by linarith
  have sqlo := mul_pos (sub_pos.mpr hslo) hqpos
  have sqhi := mul_pos (sub_pos.mpr hshi) hqpos
  have ypos : 0 < (y:K) := by linarith
  have center : 2*(y:K) ≤ q := by linarith
  have hn : 2*y ≤ q := by exact_mod_cast center
  have hny : y ≤ q := by omega
  let u : K := y-(5-s)/10*q
  have ha := (gap_identities hs (q:K) y).1
  have hb := (gap_identities hs (q:K) y).2
  change (y:K)*(q-y)-(q-2*y)^2 = u*(s*q-5*u) at ha
  change 5*((q-2*y+1:K)^2-y*(q-y))-1 = (5*u-2)*(5*u-2-s*q) at hb
  change 0 < u at hlo
  change 5*u ≤ 2 at hhi
  have hp := mul_pos hlo (show 0<s*q-5*u by linarith)
  have hprod := mul_nonneg_of_nonpos_of_nonpos (show 5*u-2≤0 by linarith)
    (show 5*u-2-s*q≤0 by linarith)
  have hl : ((q:K)-2*y)^2 < y*(q-y) := by linarith only [ha,hp]
  have hu : (y:K)*(q-y) < (q-2*y+1)^2 := by linarith only [hb,hprod]
  refine ⟨by exact_mod_cast ypos, hn, ?_, ?_⟩
  · exact_mod_cast (show (((q-2*y:ℕ):K))^2 < y*((q-y:ℕ):K) by
      simpa [Nat.cast_sub hn, Nat.cast_sub hny] using hl)
  · exact_mod_cast (show (y:K)*((q-y:ℕ):K) < (((q-2*y:ℕ):K)+1)^2 by
      simpa [Nat.cast_sub hn, Nat.cast_sub hny] using hu)

/-- The integer gap between successive squares makes the interval test exact. -/
theorem interval_of_gap {s : K} (hs : s^2=5) (hslo : 2<s)
    {q y : ℕ} (hy : 0<y) (hn : 2*y ≤ q)
    (hl : (q-2*y)^2 < y*(q-y)) (hu : y*(q-y) < (q-2*y+1)^2) :
    0 < (y:K)-(5-s)/10*q ∧ 5*((y:K)-(5-s)/10*q) < 2 := by
  have hny : y ≤ q := by omega
  have center : 2*(y:K) ≤ q := by exact_mod_cast hn
  have hqpos : 0 < (q:K) := by exact_mod_cast (show 0 < q by omega)
  have sqpos := mul_pos (show 0<s by linarith) hqpos
  have hl' : (((q-2*y:ℕ):K))^2 < y*((q-y:ℕ):K) := by exact_mod_cast hl
  have hu' : (y:K)*((q-y:ℕ):K)+1 ≤ (((q-2*y:ℕ):K)+1)^2 := by
    exact_mod_cast (show y*(q-y)+1 ≤ (q-2*y+1)^2 by omega)
  simp [Nat.cast_sub hn,Nat.cast_sub hny] at hl' hu'
  let u : K := y-(5-s)/10*q
  have ha := (gap_identities hs (q:K) y).1
  have hb := (gap_identities hs (q:K) y).2
  change (y:K)*(q-y)-(q-2*y)^2 = u*(s*q-5*u) at ha
  change 5*((q-2*y+1:K)^2-y*(q-y))-1 = (5*u-2)*(5*u-2-s*q) at hb
  have hpos : 0 < s*q-5*u := by dsimp [u]; linarith
  have hneg : 5*u-2-s*q < 0 := by linarith
  constructor
  · change 0 < u
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hpos.le
    linarith
  · change 5*u < 2
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hneg.le
    linarith

end

end FrontierMath.OeisA399306
