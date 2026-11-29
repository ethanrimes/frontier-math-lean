import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FrontierMath.A402613

open Finset

/-- Cells in rows strictly before row n. -/
def prior (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun p => p.2 ≤ p.1

@[simp] theorem mem_prior {p : ℕ × ℕ} {n : ℕ} :
    p ∈ prior n ↔ p.1 < n ∧ p.2 ≤ p.1 := by
  simp [prior]
  omega

/-- The defining inventory rule, separated into earlier rows and earlier columns. -/
def Inventory (T : ℕ × ℕ → ℕ) : Prop :=
  ∀ n k, k ≤ n → T (n,k) =
    ((prior n).filter fun p => T p = k).card +
    ((range k).filter fun j => T (n,j) = k).card

def rowSum (T : ℕ × ℕ → ℕ) (n : ℕ) := ∑ k ∈ range (n+1), T (n,k)

private theorem earlier_count_le {T : ℕ × ℕ → ℕ} (hT : Inventory T)
    {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ prior n) :
    T p ≤ ((prior n).filter fun q => T q = p.2).card := by
  obtain ⟨i,k⟩ := p
  obtain ⟨hi,hk⟩ := mem_prior.mp hp
  rw [hT i k hk]
  let a := (prior i).filter fun q => T q = k
  let b := ((range k).filter fun j => T (i,j) = k).image (fun j => (i,j))
  have hb : b.card = ((range k).filter fun j => T (i,j) = k).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hd : Disjoint a b := by
    simp only [Finset.disjoint_left, a, b, mem_filter, mem_prior, mem_image]
    rintro x ⟨⟨hx,_⟩,_⟩ ⟨j,_,rfl⟩
    exact (Nat.lt_irrefl _ hx)
  have hs : a ∪ b ⊆ (prior n).filter fun q => T q = k := by
    intro x hx
    rcases mem_union.mp hx with ha | hb'
    · obtain ⟨⟨hx,hk'⟩,he⟩ := (show (x.1 < i ∧ x.2 ≤ x.1) ∧ T x = k by simpa [a] using ha)
      exact mem_filter.mpr ⟨mem_prior.mpr ⟨lt_trans hx hi,hk'⟩,he⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_prior.mpr ⟨hi, le_trans (mem_range.mp hj).le hk⟩, he⟩
  simpa only [card_union_of_disjoint hd, hb, a] using card_le_card hs

/-- Charging the large cells to repeated small labels bounds their share of the prefix. -/
theorem prefix_bounds {T : ℕ × ℕ → ℕ} (hT : Inventory T) (n : ℕ) :
    (prior n).card ≤ 2 * rowSum T n ∧
      (n+1)*(prior n).card ≤ (2*n+1)*rowSum T n := by
  let small := (prior n).filter fun p => T p ≤ n
  let large := (prior n).filter fun p => ¬T p ≤ n
  let heavy := (range (n+1)).filter fun k => n < ((prior n).filter fun p => T p = k).card
  have hlarge : (large : Set (ℕ × ℕ)).MapsTo Prod.snd heavy := by
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨hi,hk⟩ := mem_prior.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), lt_of_lt_of_le (by omega) (earlier_count_le hT hp)⟩
  have h₁ : large.card ≤ ∑ _k ∈ heavy, n := by
    rw [card_eq_sum_card_fiberwise hlarge]
    apply sum_le_sum
    intro k _
    calc
      _ ≤ (range n).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro p hp
          exact mem_range.mpr (mem_prior.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        · intro p hp q hq he
          exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      _ = n := card_range _
  have h₂ : (∑ _k ∈ heavy, (n+1)) ≤ small.card := by
    calc
      _ ≤ ∑ k ∈ heavy, ((prior n).filter fun p => T p = k).card := by
        exact sum_le_sum fun k hk => (mem_filter.mp hk).2
      _ = _ := sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ small.card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp,hk⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)⟩
  have h₃ : small.card ≤ rowSum T n := by
    have e := sum_card_fiberwise_eq_card_filter (prior n) (range (n+1)) T
    simp only [mem_range, Nat.lt_succ_iff] at e
    change ((prior n).filter fun p => T p ≤ n).card ≤ _
    rw [← e]
    apply sum_le_sum
    intro k hk
    rw [hT n k (Nat.le_of_lt_succ (mem_range.mp hk))]
    omega
  have h₄ : small.card + large.card = (prior n).card := card_filter_add_card_filter_not ..
  simp only [sum_const] at h₁ h₂
  change large.card ≤ heavy.card*n at h₁
  change heavy.card*(n+1) ≤ small.card at h₂
  have hheavy : heavy.card*n ≤ heavy.card*(n+1) := Nat.mul_le_mul_left _ (by omega)
  constructor
  · omega
  · have ha := Nat.mul_le_mul_left (n+1) h₁
    have hb := Nat.mul_le_mul_left n h₂
    have hc : (n+1)*(heavy.card*n) = n*(heavy.card*(n+1)) := by ac_rfl
    have hd : (2*n+1)*small.card ≤ (2*n+1)*rowSum T n := Nat.mul_le_mul_left _ h₃
    rw [← h₄, Nat.mul_add]
    rw [Nat.add_mul, Nat.mul_assoc] at hd
    rw [Nat.add_mul]
    omega

/-- The inventory triangle, defined by lexicographic recursion on its cell. -/
def entry (i k : ℕ) : ℕ :=
  ((prior i).attach.filter fun p =>
    entry p.val.1 p.val.2 = k).card +
  ((range k).attach.filter fun j =>
    entry i j.val = k).card
termination_by (i,k)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (mem_prior.mp (Subtype.property _)).1
                  | exact Prod.Lex.right _ (mem_range.mp (Subtype.property _))

theorem entry_inventory : Inventory (fun p => entry p.1 p.2) := by
  intro n k _
  change entry n k = _
  conv_lhs => rw [entry]
  rw [filter_attach (fun p : ℕ × ℕ => entry p.1 p.2 = k) (prior n),
      filter_attach (fun j => entry n j = k) (range k)]
  simp

theorem rowSum_le {T : ℕ × ℕ → ℕ} (hT : Inventory T) (n : ℕ) :
    rowSum T n ≤ (prior n).card + n := by
  unfold rowSum
  calc
    _ ≤ ∑ k ∈ range (n+1), (((prior n).filter fun p => T p = k).card +
        ((range n).filter fun j => T (n,j) = k).card) := by
      apply sum_le_sum
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [hT n k hkn]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ (range_mono hkn))) _
    _ = _ := sum_add_distrib
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
      exact Nat.add_le_add (card_filter_le ..) (by simpa using
        (card_filter_le (range n) (fun j => T (n,j) ∈ range (n+1))))

theorem twice_prior_card (n : ℕ) : 2 * (prior n).card = n*(n+1) := by
  induction n with
  | zero =>
    have h : prior 0 = ∅ := by ext p; simp
    simp [h]
  | succ n ih =>
    let newRow := (range (n+1)).image (fun j => (n,j))
    have hd : Disjoint (prior n) newRow := by
      simp only [disjoint_left, mem_prior, newRow, mem_image]
      rintro p ⟨hp,_⟩ ⟨_,_,rfl⟩
      exact lt_irrefl _ hp
    have split : prior (n+1) = prior n ∪ newRow := by
      ext ⟨i,j⟩
      simp [newRow]
      omega
    have hc : newRow.card = n+1 := by
      rw [show newRow.card = (range (n+1)).card from
        card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]
    rw [split,card_union_of_disjoint hd, hc, Nat.mul_add, ih]
    simp [Nat.mul_succ, Nat.succ_mul]
    omega

/-- The row sums of A032531, OEIS A402613 (offset zero). -/
def a (n : ℕ) : ℕ := rowSum (fun p => entry p.1 p.2) n

/-- Explicit two-sided quadratic bounds on the sequence. -/
theorem quadratic_bounds (n : ℕ) :
    n*(n+1) ≤ 4*a n ∧ 2*a n ≤ n*(n+1) + 2*n := by
  have hl := (prefix_bounds entry_inventory n).1
  have hu := rowSum_le entry_inventory n
  have he := twice_prior_card n
  unfold a
  omega

end FrontierMath.A402613
