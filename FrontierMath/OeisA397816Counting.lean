import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FrontierMath.OeisA397816

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- An index outside the order gives a stationary move. -/
private def atOr (ord : Fin n ≃ V) (x : V) (i : ℕ) : V :=
  if hi : i < n then ord ⟨i, hi⟩ else x

/-- Staying in place, or moving to a neighboring position in either order. -/
def closeMoves (blue red : Fin n ≃ V) (x : V) : Finset V :=
  {x, atOr blue x ((blue.symm x).val - 1), atOr blue x ((blue.symm x).val + 1),
    atOr red x ((red.symm x).val - 1), atOr red x ((red.symm x).val + 1)}

theorem closeMoves_self (blue red : Fin n ≃ V) (x : V) : x ∈ closeMoves blue red x := by
  simp [closeMoves]

theorem closeMoves_card (blue red : Fin n ≃ V) (x : V) : (closeMoves blue red x).card ≤ 5 := by
  unfold closeMoves
  have ins {a : V} {s : Finset V} {k : ℕ} (h : s.card ≤ k) : (insert a s).card ≤ k+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)
  exact ins (ins (ins (ins (by simp))))

omit [DecidableEq V] in
private theorem atOr_val (ord : Fin n ≃ V) (x y : V) : atOr ord x (ord.symm y).val = y := by
  simp [atOr, (ord.symm y).isLt]

omit [DecidableEq V] in
private theorem one_order_move (ord : Fin n ≃ V) (x y : V)
    (h : (ord.symm x).val + 1 = (ord.symm y).val ∨
         (ord.symm y).val + 1 = (ord.symm x).val) :
    y = atOr ord x ((ord.symm x).val - 1) ∨ y = atOr ord x ((ord.symm x).val + 1) := by
  rcases h with h | h
  · right; rw [h, atOr_val]
  · left; rw [← h, Nat.add_sub_cancel, atOr_val]

theorem adjacent_mem_closeMoves (blue red : Fin n ≃ V) (x y : V)
    (h : ((blue.symm x).val + 1 = (blue.symm y).val ∨
          (blue.symm y).val + 1 = (blue.symm x).val) ∨
         ((red.symm x).val + 1 = (red.symm y).val ∨
          (red.symm y).val + 1 = (red.symm x).val)) :
    y ∈ closeMoves blue red x := by
  simp only [closeMoves, Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h
  · rcases one_order_move blue x y h with h | h <;> tauto
  · rcases one_order_move red x y h with h | h <;> tauto

/-- All endpoints reachable in a given number of moves. A stationary move
lets a shorter walk be padded to the given length. -/
def ball (moves : V → Finset V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | r+1 => (ball moves s r).biUnion moves

private theorem ball_mono {moves : V → Finset V} (stay : ∀ x, x ∈ moves x) (s : V)
    {a b : ℕ} (h : a ≤ b) : ball moves s a ⊆ ball moves s b := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih =>
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨x, ih hx, stay x⟩

private theorem ball_card {moves : V → Finset V} (bound : ∀ x, (moves x).card ≤ 5) (s : V) (r : ℕ) :
    (ball moves s r).card ≤ 5^r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    calc
      _ ≤ ∑ x ∈ ball moves s r, (moves x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ ball moves s r, 5 := Finset.sum_le_sum (fun x _ => bound x)
      _ = (ball moves s r).card * 5 := by simp
      _ ≤ 5^(r+1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ ih

private theorem chain_mem_ball {moves : V → Finset V} (source x : V) (xs : List V)
    (last : (x :: xs).getLast? = some source)
    (chain : (x :: xs).IsChain (fun a b => a ∈ moves b)) :
    x ∈ ball moves source xs.length := by
  induction xs generalizing x with
  | nil => simpa [ball] using last
  | cons y ys ih =>
    have hc := List.isChain_cons_cons.mp chain
    exact Finset.mem_biUnion.mpr ⟨y, ih y (by simpa using last) hc.2, hc.1⟩

/-- Distinct vertices accessible by paths of at most r edges are at most 5^r in number. -/
theorem endpoints_bound {k r : ℕ} (moves : V → Finset V)
    (stay : ∀ x, x ∈ moves x) (bound : ∀ x, (moves x).card ≤ 5)
    (s : V) (targets : Fin k ↪ V)
    (reach : ∀ i, ∃ xs : List V, (targets i :: xs).getLast? = some s ∧
      (targets i :: xs).IsChain (fun a b => a ∈ moves b) ∧ xs.length ≤ r) :
    k ≤ 5^r := by
  have hsub : Finset.univ.image targets ⊆ ball moves s r := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨xs, last, edges, len⟩ := reach i
    exact ball_mono stay s len (chain_mem_ball s (targets i) xs last edges)
  have h := (Finset.card_le_card hsub).trans (ball_card bound s r)
  simpa [Finset.card_image_of_injective _ targets.injective] using h

end FrontierMath.OeisA397816
