import Std
import Lean.Elab.Tactic.Omega

namespace FrontierMath.OeisA397816

/-- The edges of a vertex list have alternating colors, starting with `color`. -/
def Alternates (edge : Bool → α → α → Prop) (color : Bool) : List α → Prop
  | [] | [_] => True
  | x :: y :: xs => edge color x y ∧ Alternates edge (!color) (y :: xs)

theorem Alternates.mono {edge edge' : Bool → α → α → Prop}
    (h : ∀ c x y, edge c x y → edge' c x y) {c : Bool} {p : List α}
    (hp : Alternates edge c p) : Alternates edge' c p := by
  match p with
  | [] | [_] => trivial
  | x :: y :: xs =>
    exact ⟨h c x y hp.1, Alternates.mono h hp.2⟩

/-- Fixed points represent unmatched vertices. -/
def MatchingEdge (mate : Bool → α → α) (c : Bool) (x y : α) : Prop :=
  mate c x = y ∧ x ≠ y

-- The path is stored backwards. Earlier vertices are matched within the earlier
-- list, except for the incoming edge to the current vertex. Involution then
-- forces an available outgoing edge to lead to a fresh vertex.
private theorem extend_matching_path {cover : List α} (hcover : ∀ v, v ∈ cover)
    {mate : Bool → α → α} (hinvol : ∀ c v, mate c (mate c v) = v)
    {s t : α} (hfixed : ∀ d x, mate d x = x → x = s ∨ x = t)
    (fuel : Nat) (v : α) (c : Bool) (prev : List α)
    (hbudget : (v :: prev).length + fuel = cover.length)
    (hnodup : (v :: prev).Nodup)
    (halt : Alternates (MatchingEdge mate) (!c) (v :: prev))
    (hlast : (v :: prev).getLast? = some s)
    (hs : s ∈ (v :: prev))
    (hsopen : v = s → mate c v ≠ v)
    (hincoming : mate (!c) v ∈ (v :: prev))
    (hclosed : ∀ z ∈ prev, ∀ d, mate d z ∈ prev ∨
      (mate d z = v ∧ d = !c)) :
    ∃ p : List α, p.head? = some t ∧ p.getLast? = some s ∧ p.Nodup ∧
      ∃ first, Alternates (MatchingEdge mate) first p := by
  classical
  by_cases hstop : mate c v = v
  · have hvt : v = t := (hfixed c v hstop).resolve_left (fun h => hsopen h hstop)
    exact ⟨v :: prev, congrArg some hvt, hlast, hnodup, !c, halt⟩
  · let y := mate c v
    have hyback : mate c y = v := hinvol c v
    have hyfresh : y ∉ v :: prev := by
      intro hy
      rcases List.mem_cons.mp hy with heq | hy
      · exact hstop heq
      · rcases hclosed y hy c with h | ⟨_, h⟩
        · rw [hyback] at h
          exact (List.nodup_cons.mp hnodup).1 h
        · cases c <;> cases h
    have hnextnodup : (y :: v :: prev).Nodup := List.nodup_cons.mpr ⟨hyfresh, hnodup⟩
    cases fuel with
    | zero =>
      have hlen := hnextnodup.length_le_of_subset (fun {x} _ => hcover x)
      simp only [List.length_cons] at hlen hbudget
      omega
    | succ fuel =>
      apply extend_matching_path hcover hinvol hfixed fuel y (!c) (v :: prev)
      · simp only [List.length_cons] at hbudget ⊢
        omega
      · exact hnextnodup
      · simpa only [Bool.not_not, Alternates] using
          (show MatchingEdge mate c y v ∧
            Alternates (MatchingEdge mate) (!c) (v :: prev) from
            ⟨⟨hyback, hstop⟩, halt⟩)
      · simpa only [List.getLast?_cons_cons] using hlast
      · exact List.mem_cons_of_mem y hs
      · intro hys
        exact False.elim (hyfresh (hys.symm ▸ hs))
      · simpa only [Bool.not_not, hyback] using
          (show v ∈ y :: v :: prev from List.mem_cons_of_mem y (List.mem_cons_self))
      · intro z hz d
        rcases List.mem_cons.mp hz with rfl | hz
        · by_cases hd : d = c
          · exact Or.inr ⟨by rw [hd], by simpa only [Bool.not_not] using hd⟩
          · have hd' : d = !c := by cases c <;> cases d <;> simp_all
            exact Or.inl (hd'.symm ▸ hincoming)
        · apply Or.inl
          rcases hclosed z hz d with h | ⟨h, _⟩
          · exact List.mem_cons_of_mem _ h
          · exact List.mem_cons.mpr (Or.inl h)
termination_by fuel

/-- If the only unmatched vertices are among `s` and `t`, and exactly one
matching covers `s` when `s ≠ t`, there is an alternating simple path.
The list runs from `t` to `s`. -/
theorem matching_path (cover : List α) (hcover : ∀ x, x ∈ cover)
    (mate : Bool → α → α) (hinvol : ∀ c x, mate c (mate c x) = x)
    (s t : α) (c : Bool) (hmissing : mate (!c) s = s)
    (hstart : s ≠ t → mate c s ≠ s)
    (hfixed : ∀ d x, mate d x = x → x = s ∨ x = t) :
    ∃ p : List α, p.head? = some t ∧ p.getLast? = some s ∧ p.Nodup ∧
      ∃ first, Alternates (MatchingEdge mate) first p := by
  classical
  by_cases hst : s = t
  · subst t
    exact ⟨[s], rfl, rfl, by simp, c, trivial⟩
  · have hlen : 1 ≤ cover.length := by
      have hnd : [s].Nodup := by simp
      exact hnd.length_le_of_subset (fun {x} _ => hcover x)
    apply extend_matching_path hcover hinvol hfixed (cover.length - 1) s c []
    · simp
      omega
    · simp
    · trivial
    · rfl
    · simp
    · exact fun _ => hstart hst
    · simp [hmissing]
    · simp

end FrontierMath.OeisA397816
