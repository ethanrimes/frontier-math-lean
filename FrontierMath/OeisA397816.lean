import FrontierMath.OeisA397816Counting
import FrontierMath.OeisA397816Matchings
import FrontierMath.OeisA397816Pairings

namespace FrontierMath.OeisA397816

variable {V : Type*} {n : ℕ}

/-- A vertex-simple path whose successive edges alternate between the two
Hamiltonian orders. A shared edge may be used in either of its two colors. -/
def ProperPath (blue red : Fin n ≃ V) (p : List V) : Prop :=
  p.Nodup ∧ ∃ first, Alternates (fun c => PathAdj (if c then red else blue)) first p

private theorem alternates_chain {E : Bool → V → V → Prop} {R : V → V → Prop}
    (h : ∀ c x y, E c x y → R x y) {p : List V} {c : Bool}
    (hp : Alternates E c p) : p.IsChain R := by
  match p with
  | [] | [_] => simp
  | x :: y :: xs =>
    exact List.isChain_cons_cons.mpr ⟨h c x y hp.1, alternates_chain h hp.2⟩

/-- If all properly colored paths have at most r edges, at most 5^r
vertices from the exposed endpoint family can occur. -/
theorem half_le_pow_of_bounded (blue red : Fin n ≃ V) (hn : 0 < n) (r : ℕ)
    (bounded : ∀ p, ProperPath blue red p → p.length ≤ r+1) :
    (n+1)/2 ≤ 5^r := by
  classical
  let : Fintype V := Fintype.ofEquiv (Fin n) blue
  let f := pairingFamily blue red hn
  apply endpoints_bound (closeMoves blue red) (closeMoves_self blue red)
    (closeMoves_card blue red) f.source f.endpoint
  intro i
  obtain ⟨p, head, last, nd, c, alt⟩ := matching_path Finset.univ.toList (by simp)
    (f.step i) (f.invol i) f.source (f.endpoint i) f.first (f.source_fixed i)
    (f.source_moves i) (f.fixed_only i)
  have ha : Alternates (fun b => PathAdj (if b then red else blue)) c p := by
    apply Alternates.mono _ alt
    intro b x y edge
    obtain ⟨hxy, hne⟩ := edge
    subst y
    exact f.adjacent i b x (Ne.symm hne)
  have len := bounded p ⟨nd,c,ha⟩
  have adj : p.IsChain (fun a b => a ∈ closeMoves blue red b) := by
    apply alternates_chain _ ha
    intro b x y h
    apply adjacent_mem_closeMoves
    cases b
    · exact Or.inl (Or.symm h)
    · exact Or.inr (Or.symm h)
  cases p with
  | nil => simp at head
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst y
    exact ⟨ys, last, adj, by simpa using len⟩

/-- A uniform logarithmic lower bound for every pair of Hamiltonian paths. -/
theorem long_path (blue red : Fin n ≃ V) (r : ℕ) (h : 2*5^r < n) :
    ∃ p : List V, ProperPath blue red p ∧ r+1 < p.length := by
  by_contra! hno
  have hb := half_le_pow_of_bounded blue red (by omega) r hno
  omega

/-- The minimum, over all permutations of n vertices, of the maximum number
of vertices on a properly colored path tends to infinity (OEIS A397816).
This quantifier form avoids choosing a maximizing path or a minimizing permutation. -/
theorem forced_length_tends_to_infinity (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (blue red : Fin n ≃ Fin n),
      ∃ p : List (Fin n), ProperPath blue red p ∧ k < p.length := by
  refine ⟨2*5^k+1, ?_⟩
  intro n hn blue red
  obtain ⟨p, hp, len⟩ := long_path blue red k (by omega)
  exact ⟨p, hp, by omega⟩

end FrontierMath.OeisA397816
