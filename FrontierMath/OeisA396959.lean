import Mathlib.Data.Nat.Factors

namespace FrontierMath.A396959

/-- Prime factors counted with multiplicity (OEIS A001222). -/
def bigOmega (n : ℕ) := n.primeFactorsList.length

def PrimitiveTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a*a + b*b = c*c ∧ a.Coprime b

/-- Any permutation of these three Omega values is allowed in the OEIS rule. -/
def Realizes (s h : ℕ) : Prop :=
  ∃ a b c m x y z : ℕ, PrimitiveTriple a b c ∧
    ([bigOmega a, bigOmega b, bigOmega c].Perm [x,y,z]) ∧
    x ≤ y ∧ y ≤ z ∧ PrimitiveTriple (x+m) (y+m) (z+m) ∧
    z+m = h ∧ (z-x)*(z-y) = 2*s*s

private def skips (p lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (p%(lo+n) != 0) && skips p lo n

private theorem skips_spec (p lo n : ℕ) (h : skips p lo n = true) :
    ∀ d, lo ≤ d → d < lo+n → ¬ d ∣ p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [skips, Bool.and_eq_true, bne_iff_ne] at h
    intro d hd hd'
    by_cases e : d = lo+n
    · subst d
      exact fun hh => h.1 (Nat.mod_eq_zero_of_dvd hh)
    · exact ih h.2 d hd (by omega)

private def trial (p : ℕ) : Bool := decide (2 ≤ p) && skips p 2 (p.sqrt-1)

private theorem trial_sound {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₂,hs⟩ := h
  exact Nat.prime_def_le_sqrt.mpr ⟨h₂,
    fun d hd hds => skips_spec _ _ _ hs d hd (by omega)⟩

private theorem certified {n : ℕ} (fs : List ℕ) (hn : fs.prod = n)
    (hp : fs.all trial = true) : bigOmega n = fs.length :=
  (Nat.primeFactorsList_unique hn (fun p h => trial_sound (List.all_eq_true.mp hp p h))).length_eq.symm

set_option maxRecDepth 60000
private theorem omega_5_a : bigOmega 192608947285209962199 = 26 := by
  apply certified [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 11, 719, 47513] (by decide)
  decide +kernel

private theorem omega_5_b : bigOmega 114814126831110717440 = 28 := by
  apply certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 1721, 24061, 33053] (by decide)
  decide +kernel

private theorem omega_5_c : bigOmega 224233115962623076649 = 3 := by
  apply certified [15601, 176681569, 81349721] (by decide)
  decide +kernel

theorem realizes_5 : Realizes 5 37 := by
  refine ⟨192608947285209962199,114814126831110717440,224233115962623076649,9,3,26,28,?_,?_,by decide,by decide,?_,by decide,by decide⟩
  · unfold PrimitiveTriple
    decide
  · rw [omega_5_a,omega_5_b,omega_5_c]
    decide
  · unfold PrimitiveTriple
    decide

private theorem omega_10_a : bigOmega 67926829012082497503 = 22 := by
  apply certified [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 92503, 210601] (by decide)
  decide +kernel

private theorem omega_10_b : bigOmega 183680217442370453504 = 30 := by
  apply certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17, 37, 37, 337, 199417] (by decide)
  decide +kernel

private theorem omega_10_c : bigOmega 195837882901427382305 = 5 := by
  apply certified [5, 24889, 43237, 122849, 296273] (by decide)
  decide +kernel

theorem realizes_10 : Realizes 10 53 := by
  refine ⟨67926829012082497503,183680217442370453504,195837882901427382305,23,5,22,30,?_,?_,by decide,by decide,?_,by decide,by decide⟩
  · unfold PrimitiveTriple
    decide
  · rw [omega_10_a,omega_10_b,omega_10_c]
    decide
  · unfold PrimitiveTriple
    decide

private theorem omega_15_a : bigOmega 879061071589047 = 13 := by
  apply certified [3, 3, 3, 3, 3, 3, 3, 3, 3, 31, 43, 2129, 15737] (by decide)
  decide +kernel

private theorem omega_15_b : bigOmega 997299303371553898496 = 31 := by
  apply certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 11, 691, 2789, 11587] (by decide)
  decide +kernel

private theorem omega_15_c : bigOmega 997299303371941318985 = 6 := by
  apply certified [5, 761, 1933, 4513, 174121, 172553] (by decide)
  decide +kernel

theorem realizes_15 : Realizes 15 73 := by
  refine ⟨879061071589047,997299303371553898496,997299303371941318985,42,6,13,31,?_,?_,by decide,by decide,?_,by decide,by decide⟩
  · unfold PrimitiveTriple
    decide
  · rw [omega_15_a,omega_15_b,omega_15_c]
    decide
  · unfold PrimitiveTriple
    decide

set_option maxRecDepth 200000

private theorem omega_20_a : bigOmega 1651129325219511 = 11 := by
  apply certified [3, 3, 3, 3, 3, 3, 3, 3, 3, 67, 1252030751] (by decide)
  decide +kernel

private theorem omega_20_b : bigOmega 3518435557753487360000 = 36 := by
  apply certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 11, 23, 23, 61, 118163] (by decide)
  decide +kernel

private theorem omega_20_c : bigOmega 3518435557753874780489 = 4 := by
  apply certified [17, 6869, 409299949, 73614857] (by decide)
  decide +kernel

theorem realizes_20 : Realizes 20 97 := by
  refine ⟨1651129325219511,3518435557753487360000,3518435557753874780489,61,4,11,36,?_,?_,by decide,by decide,?_,by decide,by decide⟩
  · unfold PrimitiveTriple
    decide
  · rw [omega_20_a,omega_20_b,omega_20_c]
    decide
  · unfold PrimitiveTriple
    decide

private theorem omega_12_a : bigOmega 2923867215116353637775 = 27 := by
  apply certified [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 397, 1341101] (by decide)
  decide +kernel

private theorem omega_12_b : bigOmega 3848217765694901583872 = 36 := by
  apply certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29, 487, 2423, 26183] (by decide)
  decide +kernel

private theorem omega_12_c : bigOmega 4832988667878512816753 = 4 := by
  apply certified [13, 756253, 18604913, 26422729] (by decide)
  decide +kernel

theorem realizes_12 : Realizes 12 65 := by
  refine ⟨2923867215116353637775,3848217765694901583872,4832988667878512816753,29,4,27,36,?_,?_,by decide,by decide,?_,by decide,by decide⟩
  · unfold PrimitiveTriple
    decide
  · rw [omega_12_a,omega_12_b,omega_12_c]
    decide
  · unfold PrimitiveTriple
    decide

end FrontierMath.A396959
