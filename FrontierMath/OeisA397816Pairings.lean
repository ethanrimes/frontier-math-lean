import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Embedding.Basic

namespace FrontierMath.OeisA397816

variable {V : Type*} {n : ℕ}

/-- Adjacency along the Hamiltonian ordering. -/
def PathAdj (e : Fin n ≃ V) (x y : V) : Prop :=
  (e.symm x).val+1 = (e.symm y).val ∨ (e.symm y).val+1 = (e.symm x).val

private def partner (lo i : ℕ) := if i%2 = lo%2 then i+1 else i-1

private theorem partner_interval {lo hi i : ℕ} (hl : lo ≤ i) (hr : i < hi)
    (hp : lo%2 = hi%2) :
    lo ≤ partner lo i ∧ partner lo i < hi ∧ partner lo (partner lo i) = i ∧
    (i+1 = partner lo i ∨ partner lo i+1 = i) := by
  unfold partner
  split_ifs <;> omega

/-- Pair successive vertices in each of the intervals [lo,k) and (k,n).
Vertices below lo and the vertex k, when present, stay fixed. -/
private def indexMate (lo k i : ℕ) : ℕ :=
  if i < lo then i else if i < k then partner lo i else if i = k then i else partner (k+1) i

private theorem indexMate_spec {lo k i n : ℕ} (hi : i < n) (hlo : lo ≤ k)
    (hk : k ≤ n) (hp : lo%2 = k%2) (hs : k = n ∨ (k+1)%2 = n%2) :
    indexMate lo k i < n ∧ indexMate lo k (indexMate lo k i) = i ∧
    (indexMate lo k i = i ↔ i < lo ∨ i = k) ∧
    (indexMate lo k i ≠ i → i+1 = indexMate lo k i ∨ indexMate lo k i+1 = i) := by
  by_cases h₁ : i < lo
  · simp [indexMate,h₁,hi]
  by_cases h₂ : i < k
  · obtain ⟨lb,ub,inv,adj⟩ := partner_interval (Nat.le_of_not_lt h₁) h₂ hp
    have hn : partner lo i ≠ i := by rcases adj with h|h <;> omega
    simp [indexMate,h₁,h₂,show ¬ partner lo i < lo by omega,ub,inv,hn,
      show i ≠ k by omega,Nat.lt_of_lt_of_le ub hk,adj]
  by_cases he : i = k
  · simp [indexMate,he,show k < n by omega,show ¬k < lo by omega]
  · have hs' : (k+1)%2 = n%2 := by rcases hs with h|h <;> omega
    obtain ⟨lb,ub,inv,adj⟩ := partner_interval (lo := k+1) (i := i) (by omega) hi hs'
    have hn : partner (k+1) i ≠ i := by rcases adj with h|h <;> omega
    simp [indexMate,h₁,h₂,he,show ¬ partner (k+1) i < lo by omega,
      show ¬ partner (k+1) i < k by omega,show partner (k+1) i ≠ k by omega,
      ub,inv,hn,adj]

private def mate (e : Fin n ≃ V) {lo k : ℕ} (hlo : lo ≤ k)
    (hk : k ≤ n) (hp : lo%2 = k%2) (hs : k=n ∨ (k+1)%2 = n%2) (x : V) : V :=
  e ⟨indexMate lo k (e.symm x).val, (indexMate_spec (e.symm x).isLt hlo hk hp hs).1⟩

private theorem mate_spec (e : Fin n ≃ V) {lo k : ℕ} (hlo : lo ≤ k)
    (hk : k ≤ n) (hp : lo%2 = k%2) (hs : k=n ∨ (k+1)%2 = n%2) (x : V) :
    let m := mate e hlo hk hp hs
    m (m x) = x ∧ (m x = x ↔ (e.symm x).val < lo ∨ (e.symm x).val = k) ∧
      (m x ≠ x → PathAdj e x (m x)) := by
  obtain ⟨_,hinv,hfix,hadj⟩ := indexMate_spec (e.symm x).isLt hlo hk hp hs
  have he : ∀ y : V, (mate e hlo hk hp hs y = y) ↔ indexMate lo k (e.symm y).val = (e.symm y).val := by
    intro y
    rw [← e.symm.injective.eq_iff]
    simp [mate,Fin.ext_iff]
  dsimp only
  refine ⟨?_, (he x).trans hfix, ?_⟩
  · apply e.symm.injective
    apply Fin.ext
    simpa [mate] using hinv
  · intro hn
    simpa [PathAdj,mate] using hadj (mt (he x).mpr hn)

/-- A fixed starting vertex can reach each of these distinct vertices using a pair
of path matchings. False denotes blue and true denotes red. -/
structure PairingFamily (blue red : Fin n ≃ V) (count : ℕ) where
  source : V
  endpoint : Fin count ↪ V
  first : Bool
  step : Fin count → Bool → V → V
  invol : ∀ j c x, step j c (step j c x) = x
  source_fixed : ∀ j, step j (!first) source = source
  source_moves : ∀ j, source ≠ endpoint j → step j first source ≠ source
  fixed_only : ∀ j c x, step j c x = x → x = source ∨ x = endpoint j
  adjacent : ∀ j c x, step j c x ≠ x → PathAdj (if c then red else blue) x (step j c x)

private structure Matching (e : Fin n ≃ V) (fixed : V → Prop) where
  f : V → V
  inv : ∀ x, f (f x) = x
  fix : ∀ x, f x = x ↔ fixed x
  adj : ∀ x, f x ≠ x → PathAdj e x (f x)

private def matching (e : Fin n ≃ V) {lo k : ℕ} {fixed : V → Prop}
    (hlo : lo ≤ k) (hk : k ≤ n) (hp : lo%2 = k%2) (hs : k=n ∨ (k+1)%2 = n%2)
    (h : ∀ x : V, ((e.symm x).val < lo ∨ (e.symm x).val = k) ↔ fixed x) :
    Matching e fixed where
  f := mate e hlo hk hp hs
  inv x := (mate_spec e hlo hk hp hs x).1
  fix x := (mate_spec e hlo hk hp hs x).2.1.trans (h x)
  adj x := (mate_spec e hlo hk hp hs x).2.2

private theorem index_eq (e : Fin n ≃ V) (i : Fin n) (x : V) :
    (e.symm x).val = i.val ↔ x = e i := by
  rw [← Fin.ext_iff, ← e.symm.injective.eq_iff]
  simp

private def endMap (red : Fin n ≃ V) (lo : ℕ) (h : ∀ i : Fin ((n+1)/2), 2*i.val+lo < n) :
    Fin ((n+1)/2) ↪ V where
  toFun i := red ⟨2*i.val+lo,h i⟩
  inj' i j he := by
    have hval : 2*i.val+lo = 2*j.val+lo := congrArg Fin.val (red.injective he)
    apply Fin.ext
    omega

/-- Odd orders admit a matching with any prescribed even-indexed vertex exposed.
The blue matching always exposes the first blue vertex. -/
private def oddFamily (blue red : Fin n ≃ V) (hn : n%2 = 1) :
    PairingFamily blue red ((n+1)/2) := by
  let z : Fin n := ⟨0,by omega⟩
  have hbound (j : Fin ((n+1)/2)) : 2*j.val+0 < n := by have := j.isLt; omega
  let ep := endMap red 0 hbound
  let b : Matching blue (fun x => x = blue z) := matching blue
    (lo := 0) (k := 0) (by omega) (by omega) (by omega) (.inr (by omega)) (by
      intro x
      simpa [z] using index_eq blue z x)
  let r (j : Fin ((n+1)/2)) : Matching red (fun x => x = ep j) := matching red
    (lo := 0) (k := 2*j.val) (by omega) (by have := hbound j; omega)
    (by omega) (.inr (by omega)) (by
      intro x
      simpa [ep,endMap] using index_eq red ⟨2*j.val+0,hbound j⟩ x)
  exact {
    source := blue z, endpoint := ep, first := true
    step := fun j c => if c then (r j).f else b.f
    invol := by
      intro j c
      cases c
      · exact b.inv
      · exact (r j).inv
    source_fixed := fun _ => (b.fix _).2 rfl
    source_moves := fun j h => mt ((r j).fix _).1 h
    fixed_only := by
      intro j c x
      cases c
      · exact fun h => .inl ((b.fix _).1 h)
      · exact fun h => .inr (((r j).fix _).1 h)
    adjacent := by
      intro j c
      cases c
      · exact b.adj
      · exact (r j).adj }

/-- On even orders blue is perfect. Red exposes its first vertex and one
arbitrary odd-indexed vertex. -/
private def evenFamily (blue red : Fin n ≃ V) (hn : n%2 = 0) (hn' : 0 < n) :
    PairingFamily blue red ((n+1)/2) := by
  let z : Fin n := ⟨0,hn'⟩
  have hbound (j : Fin ((n+1)/2)) : 2*j.val+1 < n := by have := j.isLt; omega
  let ep := endMap red 1 hbound
  let b : Matching blue (fun _ => False) := matching blue
    (lo := 0) (k := n) (by omega) (by omega) (by omega) (.inl rfl) (by
      intro x
      constructor
      · rintro (hl|he)
        · exact Nat.not_lt_zero _ hl
        · exact Nat.ne_of_lt (blue.symm x).isLt he
      · exact False.elim)
  let r (j : Fin ((n+1)/2)) : Matching red (fun x => x = red z ∨ x = ep j) := matching red
    (lo := 1) (k := 2*j.val+1) (by omega) (by have := hbound j; omega)
    (by omega) (.inr (by omega)) (by
      intro x
      have e₁ := index_eq red z x
      have e₂ := index_eq red ⟨2*j.val+1,hbound j⟩ x
      change ((red.symm x).val < 1 ∨ (red.symm x).val = 2*j.val+1) ↔ _
      rw [← e₁]
      change _ ↔ (red.symm x).val = 0 ∨ x = red ⟨_,_⟩
      rw [← e₂]
      simp only
      omega)
  exact {
    source := red z, endpoint := ep, first := false
    step := fun j c => if c then (r j).f else b.f
    invol := by
      intro j c
      cases c
      · exact b.inv
      · exact (r j).inv
    source_fixed := fun j => ((r j).fix _).2 (.inl rfl)
    source_moves := fun _ _ => (b.fix _).1
    fixed_only := by
      intro j c x
      cases c
      · exact fun h => False.elim ((b.fix _).1 h)
      · exact ((r j).fix _).1
    adjacent := by
      intro j c
      cases c
      · exact b.adj
      · exact (r j).adj }

/-- Every two Hamiltonian orders on a nonempty vertex set carry a family of
alternating pairings with a common source and ceil(n/2) distinct endpoints. -/
def pairingFamily (blue red : Fin n ≃ V) (hn : 0 < n) :
    PairingFamily blue red ((n+1)/2) :=
  if he : n%2 = 0 then evenFamily blue red he hn else oddFamily blue red (by omega)

end FrontierMath.OeisA397816
