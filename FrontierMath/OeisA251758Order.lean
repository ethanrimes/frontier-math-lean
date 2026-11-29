import FrontierMath.OeisA251758Defs
import FrontierMath.OeisA251758Sort

/-!
# Ordering the consecutive-divisor sum

The divisor complement reverses the sorted list. After normalizing by the square
of the integer, corresponding pairs therefore compare in the opposite order to
their divisors. The proof cross-multiplies in the natural numbers.
-/

namespace FrontierMath.A251758

def divisorsList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun d => d ∣ n

def a (n : Nat) : Nat := n ^ 2 / adjacentSum (divisorsList n)

theorem mem_divisorsList {n d : Nat} (hn : 0 < n) :
    d ∈ divisorsList n ↔ d ∣ n := by
  simp only [divisorsList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun hd => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd⟩⟩

theorem divisorsList_strict (n : Nat) : (divisorsList n).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem sorted_eq_of_mem {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have conflict := (h y).2 (List.mem_cons_self)
      simp at conflict
  | cons x xs ih =>
    cases ys with
    | nil =>
      have conflict := (h x).1 (List.mem_cons_self)
      simp at conflict
    | cons y ys =>
      have hyx : y ≤ x := by
        have hm : x ∈ y :: ys := (h x).1 List.mem_cons_self
        rcases List.mem_cons.mp hm with hxy | hm
        · omega
        · have := (List.pairwise_cons.mp hy).1 x hm
          omega
      have hxy : x ≤ y := by
        have hm : y ∈ x :: xs := (h y).2 List.mem_cons_self
        rcases List.mem_cons.mp hm with hxy | hm
        · omega
        · have := (List.pairwise_cons.mp hx).1 y hm
          omega
      have hxy : x = y := Nat.le_antisymm hxy hyx
      subst y
      have hnx : x ∉ xs := fun hm => Nat.lt_irrefl _ ((List.pairwise_cons.mp hx).1 x hm)
      have hny : x ∉ ys := fun hm => Nat.lt_irrefl _ ((List.pairwise_cons.mp hy).1 x hm)
      congr 1
      apply ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
      intro z
      by_cases hz : z = x
      · subst z
        simp [hnx, hny]
      · simpa [hz] using h z

private theorem div_complement_dvd {n d : Nat} (hd : d ∣ n) : n / d ∣ n :=
  ⟨d, (Nat.div_mul_cancel hd).symm⟩

private theorem div_complement_positive {n d : Nat} (hn : 0 < n) (hd : d ∣ n) :
    0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)

private theorem div_complement_invol {n d : Nat} (hn : 0 < n) (hd : d ∣ n) :
    n / (n / d) = d :=
  Nat.div_eq_of_eq_mul_left (div_complement_positive hn hd) (Nat.mul_div_cancel' hd).symm

theorem divisorsList_complement_reverse {n : Nat} (hn : 0 < n) :
    ((divisorsList n).map (n / ·)).reverse = divisorsList n := by
  refine sorted_eq_of_mem ?_ (divisorsList_strict n) ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (divisorsList_strict n)
    intro x y hx hy hxy
    have hxd := (mem_divisorsList hn).mp hx
    have hyd := (mem_divisorsList hn).mp hy
    have hd : n / y ≤ n / x := Nat.div_le_div_left (Nat.le_of_lt hxy) (Nat.pos_of_dvd_of_pos hxd hn)
    apply Nat.lt_of_le_of_ne hd
    intro heq
    have := congrArg (n / ·) heq
    rw [div_complement_invol hn hyd, div_complement_invol hn hxd] at this
    omega
  · intro d
    simp only [List.mem_reverse, List.mem_map, mem_divisorsList hn]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ div_complement_dvd hx,
      fun hd => ⟨n / d, div_complement_dvd hd, div_complement_invol hn hd⟩⟩

theorem adjacentSum_eq_zip (xs : List Nat) :
    adjacentSum xs = ((xs.zip xs.tail).map fun (d, e) => d * e).sum := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    simp only [adjacentSum, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [adjacentSum_eq_zip (y :: xs)]
    rfl

private theorem adjacentSum_append_singleton (xs : List Nat) (x : Nat) :
    adjacentSum (xs ++ [x]) = adjacentSum xs + xs.getLastD 0 * x := by
  match xs with
  | [] => simp [adjacentSum]
  | [y] => simp [adjacentSum]
  | a :: b :: ys =>
    simp only [List.cons_append, adjacentSum]
    rw [← List.cons_append, adjacentSum_append_singleton (b :: ys) x]
    simp [Nat.add_assoc]

theorem adjacentSum_reverse (xs : List Nat) :
    adjacentSum xs.reverse = adjacentSum xs := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys =>
    rw [List.reverse_cons, adjacentSum_append_singleton, adjacentSum_reverse (y :: ys)]
    simp [adjacentSum, Nat.add_comm, Nat.mul_comm]

private theorem scaled_pair_le {m n x x' y y' : Nat}
    (hxy : x ≤ y) (hxy' : x' ≤ y')
    (hmx : x ∣ m) (hmx' : x' ∣ m) (hny : y ∣ n) (hny' : y' ∣ n) :
    m ^ 2 * ((n / y) * (n / y')) ≤ n ^ 2 * ((m / x) * (m / x')) := by
  have hmxp : (x * x') * ((m / x) * (m / x')) = m ^ 2 := by
    calc
      _ = (x * (m / x)) * (x' * (m / x')) := by ac_rfl
      _ = _ := by simp [Nat.mul_div_cancel' hmx, Nat.mul_div_cancel' hmx', Nat.pow_two]
  have hnyp : (y * y') * ((n / y) * (n / y')) = n ^ 2 := by
    calc
      _ = (y * (n / y)) * (y' * (n / y')) := by ac_rfl
      _ = _ := by simp [Nat.mul_div_cancel' hny, Nat.mul_div_cancel' hny', Nat.pow_two]
  rw [← hmxp, ← hnyp]
  calc
    _ = (x * x') * (((m / x) * (m / x')) * ((n / y) * (n / y'))) := by ac_rfl
    _ ≤ (y * y') * (((m / x) * (m / x')) * ((n / y) * (n / y'))) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hxy hxy')
    _ = _ := by ac_rfl

private theorem scaled_adjacent_le {m n : Nat} {xs ys : List Nat}
    (h : AlignedLE xs ys) (hxs : ∀ d ∈ xs, d ∣ m) (hys : ∀ d ∈ ys, d ∣ n) :
    m ^ 2 * adjacentSum (ys.map (n / ·)) ≤ n ^ 2 * adjacentSum (xs.map (m / ·)) := by
  induction h with
  | nil => simp [adjacentSum]
  | @cons x y xs ys hxy htail ih =>
    have hxs' : ∀ d ∈ xs, d ∣ m := fun d hd => hxs d (List.mem_cons_of_mem _ hd)
    have hys' : ∀ d ∈ ys, d ∣ n := fun d hd => hys d (List.mem_cons_of_mem _ hd)
    cases htail with
    | nil => simp [adjacentSum]
    | @cons x' y' xs' ys' hxy' hrest =>
      simp only [List.map_cons, adjacentSum, Nat.mul_add]
      exact Nat.add_le_add
        (scaled_pair_le hxy hxy' (hxs x List.mem_cons_self) (hxs' x' List.mem_cons_self)
          (hys y List.mem_cons_self) (hys' y' List.mem_cons_self))
        (ih hxs' hys')

theorem scaled_divisor_sums_le {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : AlignedLE (divisorsList m) (divisorsList n)) :
    m ^ 2 * adjacentSum (divisorsList n) ≤ n ^ 2 * adjacentSum (divisorsList m) := by
  have hbound := scaled_adjacent_le h
    (fun _ hd => (mem_divisorsList hm).mp hd) (fun _ hd => (mem_divisorsList hn).mp hd)
  rw [← divisorsList_complement_reverse hn, adjacentSum_reverse,
    ← divisorsList_complement_reverse hm, adjacentSum_reverse]
  exact hbound

theorem nine_mul_adjacent_le_of_smaller_divisors {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : AlignedLE (divisorsList m) (divisorsList n))
    (hbound : 9 * adjacentSum (divisorsList m) ≤ m ^ 2) :
    9 * adjacentSum (divisorsList n) ≤ n ^ 2 := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 2) hm)
  calc
    m ^ 2 * (9 * adjacentSum (divisorsList n)) =
        9 * (m ^ 2 * adjacentSum (divisorsList n)) := by ac_rfl
    _ ≤ 9 * (n ^ 2 * adjacentSum (divisorsList m)) :=
      Nat.mul_le_mul_left _ (scaled_divisor_sums_le hm hn h)
    _ = n ^ 2 * (9 * adjacentSum (divisorsList m)) := by ac_rfl
    _ ≤ n ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ hbound
    _ = _ := Nat.mul_comm _ _

theorem a_le_divisor {n d : Nat} (hn : 0 < n) (hd : d ∣ n) (hdone : 1 < d) :
    a n ≤ d := by
  have hone := (mem_divisorsList hn).mpr (Nat.one_dvd n)
  have hdmem := (mem_divisorsList hn).mpr hd
  have hstrict := divisorsList_strict n
  have hcompl : adjacentSum (divisorsList n) =
      adjacentSum ((divisorsList n).map (n / ·)) := by
    calc
      _ = adjacentSum ((divisorsList n).map (n / ·)).reverse := by
        rw [divisorsList_complement_reverse hn]
      _ = _ := adjacentSum_reverse _
  cases hlist : divisorsList n with
  | nil => simp [hlist] at hone
  | cons x xs =>
    cases xs with
    | nil =>
      simp [hlist] at hone hdmem
      omega
    | cons y ys =>
      rw [hlist] at hone hdmem hstrict hcompl
      have hxpos : 0 < x := Nat.pos_of_dvd_of_pos ((mem_divisorsList hn).mp
        (hlist ▸ List.mem_cons_self)) hn
      have hx : x = 1 := by
        rcases List.mem_cons.mp hone with eq | htail
        · exact eq.symm
        · have := (List.pairwise_cons.mp hstrict).1 1 htail
          omega
      have hy : y ≤ d := by
        rcases List.mem_cons.mp hdmem with eq | htail
        · omega
        · rcases List.mem_cons.mp htail with eq | hrest
          · omega
          · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).1 d hrest)
      have hymem : y ∈ divisorsList n := by
        rw [hlist]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hydvd := (mem_divisorsList hn).mp hymem
      have hfloor : n ^ 2 ≤ adjacentSum (divisorsList n) * d := by
        rw [hlist, hcompl, hx]
        simp only [List.map_cons, adjacentSum, Nat.div_one]
        calc
          _ = n * (y * (n / y)) := by rw [Nat.mul_div_cancel' hydvd, Nat.pow_two]
          _ ≤ n * (d * (n / y)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
          _ = (n * (n / y)) * d := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact Nat.div_le_of_le_mul hfloor

theorem a_ne_eight_of_nine_bound {n : Nat}
    (h : 9 * adjacentSum (divisorsList n) ≤ n ^ 2) : a n ≠ 8 := by
  by_cases hpos : 0 < adjacentSum (divisorsList n)
  · have h9 : 9 ≤ a n := (Nat.le_div_iff_mul_le hpos).mpr h
    omega
  · have hz : adjacentSum (divisorsList n) = 0 := by omega
    simp [a, hz]

end FrontierMath.A251758
