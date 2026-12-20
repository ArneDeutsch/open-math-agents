import OMAReductions.R_arxiv_2504_12095_R1_H2_R1

-- Reduction of arxiv-2504.12095.R1.H2.R1.H3
-- Credit: @ArneDeutsch
/-!
# Cuts and six-cycles in cubic bipartite 2-factor Hamiltonian graphs

Assume every cut with at least two vertices on each side has size at
least four. We rule out a cut of size four with at least three vertices
on each side. Its edges would be independent and meet two vertices of
each color on each side. A neighborhood count and Hall's theorem extend
the four edges to a perfect matching. Its complement would be a
disconnected 2-factor.

In particular, except at order six, a square is impossible. Counting
second neighbors now gives at least fourteen vertices. At equality we
reconstruct the incidence graph of the Fano plane in binary coordinates.

Below order thirty, counting third neighbors forces a six-cycle.
For every six-cycle the six crossing edges are independent. If the
vertices outside its closed neighborhood satisfied Hall, we could
again extend the cut to a perfect matching. Failure of Hall forces
a pair of tight sets of opposite colors, each of size one or at
least four. This rules out order eighteen. At order twenty-two the
sizes would be one and five. The five points on seven lines yield
another six-cycle for which a singleton on either side is impossible.

The two open steps are to force a six-cycle at orders at least thirty
and to find a disconnected 2-factor at orders at least twenty-six when
there is a six-cycle and every six-cycle has such a pair of tight sets.

For the context of the girth reduction see Gorsky, Johanni and Wiederrecht,
https://arxiv.org/abs/2408.08128, Section 1.

We use the regular bipartite counting and matching deletion lemmas from
the parent reduction, adapted there from the H1 proof by @bigdegenenergy.
-/

namespace FourCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {n : ℕ} {S U V : Finset (Fin n)} {G D : SimpleGraph (Fin n)}

lemma internal (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

lemma swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ y ∈ T, (G.neighborSet y ∩ (S : Set (Fin n))).ncard := by
  rw [internal, internal, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl

lemma flip_cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ x ∈ Sᶜ, (G.neighborSet x \ (↑(Sᶜ) : Set (Fin n))).ncard) =
      ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  have h := swap G Sᶜ S
  rw [Finset.coe_compl] at *
  simp only [Set.sdiff_eq, compl_compl]
  exact h

lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

lemma partition_count (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (S U V : Finset (Fin n))
    (sub : ∀ x ∈ U, ∀ y, G.Adj x y → (y ∈ S ↔ y ∈ V)) :
    (∑ x ∈ U, (G.neighborSet x \ (S : Set (Fin n))).ncard) +
    (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = U.card * 3 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have eq : G.neighborSet x ∩ (V : Set (Fin n)) =
          G.neighborSet x ∩ (S : Set (Fin n)) := by
        ext y
        exact and_congr_right fun e => (sub x hx y e).symm
      rw [eq]
      exact (parts G S x).trans (reg x)
    _ = _ := by simp

/-- A repeated endpoint would expose a smaller cut by removing it. -/
lemma unique_out (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x : Fin n} (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let T := S.erase x
  have ds : T.card + 1 = S.card := Finset.card_erase_add_one hx
  have low := big T (by omega) (by omega)
  have expand (A : Finset (Fin n)) :
      (∑ y ∈ S, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) =
      (∑ y ∈ T, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) +
        (G.neighborSet x ∩ (A : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (T : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, T, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := partition_count reg S S S (fun _ _ _ _ => Iff.rfl)
  rw [expand S, swap G T S, expand T, ex] at h
  have := partition_count reg T T T (fun _ _ _ _ => Iff.rfl)
  have p := parts G S x
  rw [reg] at p
  omega

/-- Each color accounts for two of the four crossing edges. -/
lemma balanced (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4) :
    (∑ x ∈ S.filter (fun z => c z = i), (G.neighborSet x \ (S : Set (Fin n))).ncard) = 2 := by
  let A := S.filter fun z => c z = i
  let B := S.filter fun z => ¬ c z = i
  have ha := partition_count reg S A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg S B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by
      have := c.valid e
      omega
    simp [A,eq])
  rw [swap] at hb
  have tot := (Finset.sum_filter_add_sum_filter_not S (fun z => c z = i)
    (fun x => (G.neighborSet x \ (S : Set (Fin n))).ncard)).trans hc
  unfold A B at ha hb
  omega

/-- The cut bound gives two spare neighbors. Count the edges of U ∪ V
when U is monochromatic and V contains all its neighbors in the other
color class. All 3|U| edges from U are internal. -/
lemma gain (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y ≠ i)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (non : U.Nonempty) (sm : (U ∪ V).card + 2 ≤ n) : U.card + 2 ≤ V.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ U → x ∈ V → False from fun x h k => other x k (one x h))
  have a := partition_count reg (U ∪ V) U V (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (U ∪ V) V U (by
    intro x hx y e
    have ne : y ∉ V := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ U, (G.neighborSet x \ (↑(U ∪ V) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  have low : 2 ≤ (U ∪ V).card := by
    obtain ⟨x,hx⟩ := non
    have bound := Set.ncard_le_ncard
      (show G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) from
        fun y e => Finset.mem_union_right _ (all x hx y e))
    rw [reg,Set.ncard_coe_finset] at bound
    omega
  have bound := big (U ∪ V) low sm
  rw [Finset.sum_union dj] at bound
  omega

/-- After reserving all cut edges, the vertices away from the boundary
still satisfy Hall's inequality on each shore and in each color. -/
lemma interior (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    (one : ∀ x ∈ U, c x = i) (sub : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ V) :
    U.card ≤ V.card := by
  by_cases hn : U.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let N := S.filter fun y => ∃ x ∈ U, G.Adj x y
  have ns : N ⊆ S := Finset.filter_subset _ _
  have other : ∀ y ∈ N, c y ≠ i := by
    intro y hy
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp hy).2
    exact fun eq => c.valid e ((one x hx).trans eq.symm)
  have size := Finset.card_le_card (Finset.union_subset sub ns)
  have grow := gain c i reg big one other
    (fun x hx y e => Finset.mem_filter.mpr ⟨free x hx y e,x,hx,e⟩) hn (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have js : N \ V ⊆ S.filter (fun y => c y = j) := by
    intro y hy
    have h := (Finset.mem_sdiff.mp hy).1
    have := other y h
    exact Finset.mem_filter.mpr ⟨ns h,by omega⟩
  have lost : (N \ V).card ≤ 2 := by
    calc
      _ = ∑ _y ∈ N \ V, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ N \ V, (G.neighborSet y \ (S : Set (Fin n))).ncard := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp h).2
        have no : ¬ ∀ z, G.Adj y z → z ∈ S := fun hz => hv (keep x hx y e hz)
        push Not at no
        obtain ⟨z,g,hz⟩ := no
        exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨g,hz⟩)
      _ ≤ ∑ y ∈ S.filter (fun y => c y = j), (G.neighborSet y \ (S : Set (Fin n))).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg js (fun _ _ _ => Nat.zero_le _)
      _ = 2 := balanced c j reg hc
  have le : N ⊆ V ∪ (N \ V) := by
    intro y hy
    by_cases h : y ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  have := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  omega

/-- Split Hall's inequality when a vertex class maps into a prescribed
class and its complement maps into the complementary class. -/
lemma split_count (D : SimpleGraph (Fin n)) (p q : Fin n → Prop)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V)
    (sep : ∀ x ∈ U, ∀ y, D.Adj x y → (p x ↔ q y))
    (yes : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card)
    (no : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ ¬ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card) :
    U.card ≤ V.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := U) p,
    ← Finset.card_filter_add_card_filter_not (s := V) q]
  apply Nat.add_le_add
  · apply yes _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,(sep x hu y e).mp hp⟩
  · apply no _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,mt (sep x hu y e).mpr hp⟩

lemma hall_shore (c : G.Coloring (Fin 2))
    (count : ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S) →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ Y) →
      X.card ≤ Y.card)
    (sub : D ≤ G) (inside : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → D.Adj x y)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
    U.card ≤ V.card := by
  have work (i : Fin 2) (X Y : Finset (Fin n)) (xs : X ⊆ U)
      (one : ∀ x ∈ X, c x = i) (edges : ∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) :
      X.card ≤ Y.card :=
    count i X Y one (xs.trans inside)
      (fun x hx => free x (xs hx))
      (fun x hx y e f => edges x hx y (keep x (xs hx) y e f))
  refine split_count D (fun x => c x = 0) (fun y => c y ≠ 0) adj ?_ ?_ ?_
  · intro x _ y e
    have := c.valid (sub e)
    omega
  · intro X Y hx
    exact work 0 X Y (fun _ h => (hx _ h).1) (fun _ h => (hx _ h).2)
  · intro X Y hx
    exact work 1 X Y (fun _ h => (hx _ h).1) (fun x h => by have := (hx x h).2; omega)

lemma independent (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x y z} (e : G.Adj x y) (f : G.Adj x z)
    (ey : ¬ (x ∈ S ↔ y ∈ S)) (ez : ¬ (x ∈ S ↔ z ∈ S)) : y = z := by
  by_cases hx : x ∈ S
  · have u := unique_out reg big sz st hc hx
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y ⟨e,fun hy => ey (iff_of_true hx hy)⟩
      z ⟨f,fun hz => ez (iff_of_true hx hz)⟩
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have u := unique_out reg big (S := Sᶜ) (by omega) (by omega)
      ((flip_cut G S).trans hc) (Finset.mem_compl.mpr hx)
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y
      ⟨e,fun hy => ey (iff_of_false hx (Finset.mem_compl.mp hy))⟩ z
      ⟨f,fun hz => ez (iff_of_false hx (Finset.mem_compl.mp hz))⟩

/-- Keep all crossing edges and only those internal edges whose endpoints
have no crossing edge. Hall's theorem on this graph forces the cut. -/
lemma extend_cut (bip : G.IsBipartite)
    (c : G.Coloring (Fin 2))
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    (count : ∀ (S' : Finset (Fin n)), S' = S ∨ S' = Sᶜ → ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S' → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S') →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S') → y ∈ Y) →
      X.card ≤ Y.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  let free := fun x => ∀ y, G.Adj x y → (x ∈ S ↔ y ∈ S)
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ S ↔ y ∈ S) → free x ∧ free y)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun eq => (h.2 eq.symm).symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ G := fun _ _ h => h.1
  have db : D.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ e => b.mem_of_adj (le e)⟩
  have sep (x y) (e : D.Adj x y) : free x ↔ free y :=
    ⟨fun h => (e.2 (h y e.1)).2,fun h => (e.2 (h x e.1.symm).symm).1⟩
  have diff {x y} (e : G.Adj x y) (h : ¬ (x ∈ S ↔ y ∈ S)) : D.Adj x y :=
    ⟨e,fun ee => (h ee).elim⟩
  have hall (U V : Finset (Fin n)) (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
      U.card ≤ V.card := by
    refine split_count D free free adj (fun x _ => sep x) ?_ ?_
    · intro X Y hX edges
      refine split_count D (· ∈ S) (· ∈ S) edges (fun x hx y e => (hX x hx).2 y e.1) ?_ ?_
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count S (.inl rfl)) le (fun x hx => (ha x hx).2)
          (fun x hx y e => (fr x hx y e).mp (ha x hx).2) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g => iff_of_true (eq.mp (ha x hx).2) (f z g)⟩⟩
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count Sᶜ (.inr rfl)) le
          (fun x hx => Finset.mem_compl.mpr (ha x hx).2)
          (fun x hx y e => Finset.mem_compl.mpr (mt (fr x hx y e).mpr (ha x hx).2)) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g =>
          iff_of_false (mt eq.mpr (ha x hx).2) (Finset.mem_compl.mp (f z g))⟩⟩
    · intro X Y hX edges
      have ex (x : X) : ∃ y, G.Adj x.val y ∧ ¬ (x.val ∈ S ↔ y ∈ S) := by
        have no : ¬ free x.val := (hX x.val x.property).2
        unfold free at no
        exact not_forall.mp no |>.imp fun _ h => Classical.not_imp.mp h
      choose f hf using ex
      let g : X → Y := fun x => ⟨f x,edges _ x.property _ (diff (hf x).1 (hf x).2)⟩
      apply Finset.card_le_card_of_injective (f := g)
      intro x y he
      have eq : f x = f y := congrArg Subtype.val he
      have hy := hf y
      rw [← eq] at hy
      exact Subtype.ext (indep (hf x).1.symm hy.1.symm
        (fun h => (hf x).2 h.symm) (fun h => hy.2 h.symm))
  obtain ⟨M,hm⟩ := exists_isPerfectMatching_of_forall_ncard_le db (by
    intro W
    have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [card W, card (⋃ x ∈ W, D.neighborSet x)]
    refine hall _ _ ?_
    intro x hx y e
    have mem (Z : Set (Fin n)) (hy : y ∈ Z) : y ∈ Z.toFinset := Set.mem_toFinset.mpr hy
    apply mem
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Set.mem_toFinset.mp hx,e⟩⟩)
  let P := G.toSubgraph M.spanningCoe (show M.spanningCoe ≤ G from fun _ _ e => le (M.adj_sub e))
  refine ⟨P, (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr hm, ?_⟩
  intro x y e h
  obtain ⟨z,f,_⟩ := Subgraph.isPerfectMatching_iff.mp hm x
  have g : D.Adj x z := M.adj_sub f
  have ne : ¬ (x ∈ S ↔ z ∈ S) := fun eq => h ((g.2 eq).1 y e)
  have := indep g.1 e ne h
  subst z
  exact f

/-- Reserving all crossing edges in a matching disconnects its complement. -/
lemma no_extension (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (extn : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y) : False := by
  obtain ⟨M,hm,all⟩ := extn
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ g => ⟨g.1.symm,fun k => g.2 k.symm⟩⟩
      loopless := ⟨fun _ g => g.1.ne rfl⟩ }
  have d : ∀ x, (F.neighborSet x).ncard = 2 := (delete_matching_regular M hm reg).2.1
  have rd : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  have conn : F.Connected := tf.2 F (fun _ _ g => g.1) (by convert rd)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  have low := (TourCuts.two_crossings rd conn S a b ha (Finset.mem_compl.mp hb)).1
  have zero : (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have sub : F.neighborSet x ⊆ (S : Set (Fin n)) := by
      intro y e
      by_contra hy
      exact e.2 (all x y e.1 (fun eq => hy (eq.mp hx)))
    rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  omega

/-- The complement of a perfect matching containing the entire cut
would be a 2-factor unable to cross the cut. -/
lemma strong_cut (bip : G.IsBipartite)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (S : Finset (Fin n)) (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n) :
    5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  by_contra! h
  have lower := big S (by omega) (by omega)
  have hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4 := by omega
  obtain ⟨c⟩ := bip
  apply no_extension reg tf sz st
  refine extend_cut ⟨c⟩ c (independent reg big sz st hc) ?_
  rintro T (rfl | rfl) i X Y
  · exact interior c i reg big st hc
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl,Fintype.card_fin]
    exact interior c i reg big (by omega) ((flip_cut G S).trans hc)

/-- Two distinct common neighbors give a square. Each of its four
vertices sends at most one edge outside, violating the improved bound. -/
lemma square_free (reg : ∀ v, (G.neighborSet v).ncard = 3) (hn : 7 ≤ n)
    (strong : ∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)
    (a b : Fin n) (ab : a ≠ b) : (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1 := by
  refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
  rintro x ⟨ax,bx⟩ y ⟨ay,by'⟩
  by_contra xy
  change G.Adj a x at ax
  change G.Adj a y at ay
  change G.Adj b x at bx
  change G.Adj b y at by'
  let S : Finset (Fin n) := {a,b,x,y}
  have size : S.card = 4 := by
    simp [S,ab,xy,ax.ne,ay.ne,bx.ne,by'.ne]
  have low := strong S (by omega) (by omega)
  have bound (z u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (e : G.Adj z u) (f : G.Adj z v) : (G.neighborSet z \ (S : Set (Fin n))).ncard ≤ 1 := by
    have sub : ({u,v} : Set (Fin n)) ⊆ G.neighborSet z ∩ (S : Set (Fin n)) := by
      rintro w (rfl | hw)
      · exact ⟨e,hu⟩
      · obtain rfl : w = v := hw
        exact ⟨f,hv⟩
    have h := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ne] at h
    have p := parts G S z
    rw [reg] at p
    omega
  have high : (∑ z ∈ S, (G.neighborSet z \ (S : Set (Fin n))).ncard) ≤ ∑ _z ∈ S, (1 : ℕ) := by
    refine Finset.sum_le_sum fun z hz => ?_
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact bound _ _ _ (by simp [S]) (by simp [S]) xy ax ay
    · exact bound _ _ _ (by simp [S]) (by simp [S]) xy bx by'
    · exact bound _ _ _ (by simp [S]) (by simp [S]) ab ax.symm bx.symm
    · exact bound _ _ _ (by simp [S]) (by simp [S]) ab ay.symm by'.symm
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at high
  omega

lemma degree_fin (reg : ∀ x, (G.neighborSet x).ncard = 3) (x : Fin n) :
    (G.neighborFinset x).card = 3 := by
  rw [← Set.ncard_coe_finset, G.coe_neighborFinset, reg]

lemma ring_size (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (v) :
    ((G.neighborFinset v).biUnion fun x => (G.neighborFinset x).erase v).card = 6 := by
  let f := fun x => (G.neighborFinset x).erase v
  have dj : (↑(G.neighborFinset v) : Set (Fin n)).PairwiseDisjoint f := by
    intro x hx y hy ne
    have vx := (G.mem_neighborFinset v x).mp hx
    have vy := (G.mem_neighborFinset v y).mp hy
    refine Finset.disjoint_left.mpr ?_
    intro z zx zy
    obtain ⟨nz,hx'⟩ := Finset.mem_erase.mp zx
    have hy' := (Finset.mem_erase.mp zy).2
    exact nz ((Set.ncard_le_one (Set.toFinite _)).mp (sq x y ne)
      z ⟨(G.mem_neighborFinset _ _).mp hx',(G.mem_neighborFinset _ _).mp hy'⟩
      v ⟨vx.symm,vy.symm⟩)
  rw [Finset.card_biUnion dj]
  have eq (x) (hx : x ∈ G.neighborFinset v) : (f x).card = 2 := by
    unfold f
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hx).symm),degree_fin reg]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,degree_fin reg]
  rfl

/-- At distance two from v there are three disjoint pairs, all in the
same color class as v. -/
lemma second_ring {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (v) (hv : v ∈ s.toFinset) :
    7 ≤ s.toFinset.card ∧ (s.toFinset.card = 7 →
      ∀ w ∈ s, w ≠ v → ∃ x, G.Adj v x ∧ G.Adj x w) := by
  let f := fun x => (G.neighborFinset x).erase v
  have size : ((G.neighborFinset v).biUnion f).card = 6 := ring_size reg sq v
  have sub : (G.neighborFinset v).biUnion f ⊆ s.toFinset.erase v := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨nz,e⟩ := Finset.mem_erase.mp hz
    have xt := isBipartiteWith_neighborSet_subset b (Set.mem_toFinset.mp hv)
      ((G.mem_neighborFinset _ _).mp hx)
    exact Finset.mem_erase.mpr ⟨nz,Set.mem_toFinset.mpr
      (isBipartiteWith_neighborSet_subset b.symm xt ((G.mem_neighborFinset _ _).mp e))⟩
  have h := Finset.card_le_card sub
  rw [size,Finset.card_erase_of_mem hv] at h
  refine ⟨by omega,?_⟩
  intro seven w hw ne
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size,Finset.card_erase_of_mem hv,seven])
  have mem := Finset.mem_erase.mpr ⟨ne,Set.mem_toFinset.mpr hw⟩
  rw [← eq] at mem
  obtain ⟨x,hx,hxw⟩ := Finset.mem_biUnion.mp mem
  exact ⟨x,(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hxw).2⟩

/-- At order at most six, both color classes must have size three
and every edge between them must be present. -/
lemma six (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hn : n ≤ 6) (pos : 0 < n) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  obtain ⟨eq,bal⟩ := b.card_eq_of_regular (by decide : 1 ≤ 3) reg
  have univ := b.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) reg
  have dis := Set.disjoint_left.mp b.disjoint
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  have ge := Set.ncard_le_ncard (isBipartiteWith_neighborSet_subset b (Set.mem_toFinset.mp hv))
  have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [reg,card t] at ge
  have ts : t.ncard = 3 := by rw [card]; omega
  have tc : t = sᶜ := by
    ext x
    have h : x ∈ s ∪ t := univ ▸ Set.mem_univ x
    exact ⟨fun ht hs => dis hs ht,fun hs => h.resolve_left hs⟩
  have full (x) (hx : x ∈ s) : G.neighborSet x = t :=
    Set.eq_of_subset_of_ncard_le (isBipartiteWith_neighborSet_subset b hx) (by rw [ts,reg])
  let a : s ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [← Set.toFinset_card]; omega)
  let d : ↥(sᶜ : Set (Fin n)) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    change (sᶜ : Set (Fin n)).ncard = 3
    rw [← tc]; exact ts)
  let f := (Equiv.sumCongr a.symm d.symm).trans (Equiv.Set.sumCompl s)
  have adj (x : s) (y : ↥(sᶜ : Set (Fin n))) : G.Adj x.val y.val := by
    change y.val ∈ G.neighborSet x.val
    rw [full _ x.property,tc]
    exact y.property
  have left (x y : s) : ¬ G.Adj x.val y.val :=
    fun e => dis y.property (isBipartiteWith_neighborSet_subset b x.property e)
  have right (x y : ↥(sᶜ : Set (Fin n))) : ¬ G.Adj x.val y.val :=
    fun e => y.property (isBipartiteWith_neighborSet_subset b.symm
      (show x.val ∈ t by rw [tc]; exact x.property) e)
  have iso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g G := by
    refine ⟨f,?_⟩
    rintro (x|x) (y|y)
    · exact iff_of_false (left (a.symm x) (a.symm y)) (by simp [completeBipartiteGraph])
    · exact iff_of_true (adj (a.symm x) (d.symm y)) (by simp [completeBipartiteGraph])
    · exact iff_of_true (adj (a.symm y) (d.symm x)).symm (by simp [completeBipartiteGraph])
    · exact iff_of_false (right (d.symm x) (d.symm y)) (by simp [completeBipartiteGraph])
  exact ⟨iso.symm⟩

/- The seven nonzero binary vectors. The rows below give, for each
linear form, the three nonzero vectors in its kernel. -/
set_option maxHeartbeats 1800000 in
lemma coordinates :
    ∃ e : Fin 7 ≃ FanoVector, ∀ i j : Fin 7,
    (∑ k, (e i).val k * (e j).val k) = 0 ↔
      i = (![1,0,0,0,2,1,3] : Fin 7 → Fin 7) j ∨
      i = (![2,2,1,3,4,5,4] : Fin 7 → Fin 7) j ∨
      i = (![3,5,4,6,6,6,5] : Fin 7 → Fin 7) j := by
  let f : Fin 7 → Fin 3 → ZMod 2 :=
    ![![0,0,1],![1,0,0],![0,1,0],![1,1,0],![1,0,1],![0,1,1],![1,1,1]]
  have nz : ∀ i, f i ≠ 0 := by
    unfold f
    decide
  let g : Fin 7 → FanoVector := fun i => ⟨f i,nz i⟩
  have inj : Function.Injective f := by
    change ∀ ⦃i j⦄, f i = f j → i = j
    unfold f
    decide
  have bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    simp [FanoVector,ZMod.card]
  refine ⟨Equiv.ofBijective g bij,?_⟩
  change ∀ i j, (∑ k, f i k * f j k) = 0 ↔ _
  simp only [Fin.sum_univ_three]
  unfold f
  decide

lemma triple {v a b c : Fin n} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborSet v = {a,b,c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [reg,Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]

lemma third {v a b : Fin n} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c, G.neighborSet v = {a,b,c} ∧ G.Adj v c := by
  have ex : ¬ G.neighborSet v ⊆ ({a,b} : Set (Fin n)) := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [reg,Set.ncard_pair ab] at this
    omega
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp ex
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact ⟨c,triple reg ab (Ne.symm h.1) (Ne.symm h.2) ha hb hc,hc⟩

/- Label a color class by a center and the three pairs in its second
ring. The first element of each pair is specified in advance. -/
set_option maxHeartbeats 600000 in
lemma labels {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (size : s.toFinset.card = 7)
    {p u v w a₁ a₂ a₃ : Fin n} (hp : p ∈ s)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (pu : G.Adj p u) (pv : G.Adj p v) (pw : G.Adj p w)
    (n₁ : a₁ ≠ p) (n₂ : a₂ ≠ p) (n₃ : a₃ ≠ p)
    (e₁ : G.Adj u a₁) (e₂ : G.Adj v a₂) (e₃ : G.Adj w a₃) :
    ∃ P : Fin 7 → Fin n, Function.Injective P ∧ (∀ i, P i ∈ s) ∧
      P 0 = p ∧ P 1 = a₁ ∧ P 2 = a₂ ∧ P 3 = a₃ ∧
      G.neighborSet u = {P 0,P 1,P 4} ∧ G.neighborSet v = {P 0,P 2,P 5} ∧
      G.neighborSet w = {P 0,P 3,P 6} := by
  obtain ⟨x,hx,ex⟩ := third reg n₁.symm pu.symm e₁
  obtain ⟨y,hy,ey⟩ := third reg n₂.symm pv.symm e₂
  obtain ⟨z,hz,ez⟩ := third reg n₃.symm pw.symm e₃
  let P : Fin 7 → Fin n := ![p,a₁,a₂,a₃,x,y,z]
  have side {r q} (pr : G.Adj p r) (rq : G.Adj r q) : q ∈ s :=
    isBipartiteWith_neighborSet_subset b.symm (isBipartiteWith_neighborSet_subset b hp pr) rq
  have inside (i) : P i ∈ s := by
    fin_cases i
    · exact hp
    · exact side pu e₁
    · exact side pv e₂
    · exact side pw e₃
    · exact side pu ex
    · exact side pv ey
    · exact side pw ez
  let f : Fin 7 → s := fun i => ⟨P i,inside i⟩
  have onto : Function.Surjective f := by
    rintro ⟨q,hq⟩
    suffices h : ∃ i, P i = q by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,Subtype.ext hi⟩
    by_cases ne : q = p
    · exact ⟨0,ne.symm⟩
    obtain ⟨r,er,hr⟩ := (second_ring b reg sq p (Set.mem_toFinset.mpr hp)).2 size q hq ne
    have mem : r ∈ G.neighborSet p := er
    rw [triple reg uv uw vw pu pv pw] at mem
    have m : q ∈ G.neighborSet r := hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl | rfl | rfl
    · rw [hx] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨1,h.symm⟩) (fun h => ⟨4,h.symm⟩)
    · rw [hy] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨2,h.symm⟩) (fun h => ⟨5,h.symm⟩)
    · rw [hz] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨3,h.symm⟩) (fun h => ⟨6,h.symm⟩)
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto,by rw [Fintype.card_fin,← Set.toFinset_card,size]⟩
  exact ⟨P,fun _ _ h => bij.1 (Subtype.ext h),inside,rfl,rfl,rfl,rfl,hx,hy,hz⟩

lemma table_iso {s t : Set (Fin n)} (b : G.IsBipartiteWith s t) (hn : n = 14)
    {P L : Fin 7 → Fin n} (ip : Function.Injective P) (il : Function.Injective L)
    (ps : ∀ i, P i ∈ s) (lt : ∀ j, L j ∈ t)
    (row : ∀ j : Fin 7, G.neighborSet (L j) =
      {P ((![1,0,0,0,2,1,3] : Fin 7 → Fin 7) j),
       P ((![2,2,1,3,4,5,4] : Fin 7 → Fin 7) j),
       P ((![3,5,4,6,6,6,5] : Fin 7 → Fin 7) j)}) :
    Nonempty (G ≃g heawood) := by
  obtain ⟨e,he⟩ := coordinates
  let f : FanoVector ⊕ FanoVector → Fin n := Sum.elim (P ∘ e.symm) (L ∘ e.symm)
  have dis := Set.disjoint_left.mp b.disjoint
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (e.symm.injective (ip h))
    · change P (e.symm x) = L (e.symm y) at h
      exact (dis (ps _) (h.symm ▸ lt (e.symm y))).elim
    · change L (e.symm x) = P (e.symm y) at h
      exact (dis (ps _) (h ▸ lt (e.symm x))).elim
    · exact congrArg Sum.inr (e.symm.injective (il h))
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩
    rw [Fintype.card_sum,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,hn]
  have lr (x y : FanoVector) :
      G.Adj (P (e.symm x)) (L (e.symm y)) ↔ heawood.Adj (.inl x) (.inr y) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [e.symm_apply_apply,e.symm_apply_apply,G.adj_comm,← mem_neighborSet,row]
    simp [heawood, fromRel_adj, he, ip.eq_iff]
  have iso : heawood ≃g G := by
    refine ⟨Equiv.ofBijective f bij,?_⟩
    rintro (x|x) (y|y)
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact fun g => dis (ps (e.symm y)) (isBipartiteWith_neighborSet_subset b (ps (e.symm x)) g)
    · exact lr x y
    · exact (G.adj_comm _ _).trans ((lr y x).trans (heawood.adj_comm _ _))
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact fun g => dis (isBipartiteWith_neighborSet_subset b.symm (lt (e.symm x)) g) (lt (e.symm y))
  exact ⟨iso.symm⟩

/- Four lines are known. Each remaining line is the third line on a
specified point. It also contains each of the two points missed by
the first two lines on that point. -/
set_option maxHeartbeats 650000 in
lemma finish_labels {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (hn : n = 14) (size : s.toFinset.card = 7)
    {P L : Fin 7 → Fin n} (ip : Function.Injective P) (il : Function.Injective L)
    (ps : ∀ i, P i ∈ s) (lt : ∀ j, L j ∈ t)
    (r₀ : G.neighborSet (L 0) = {P 1,P 2,P 3})
    (r₁ : G.neighborSet (L 1) = {P 0,P 2,P 5})
    (r₂ : G.neighborSet (L 2) = {P 0,P 1,P 4})
    (r₃ : G.neighborSet (L 3) = {P 0,P 3,P 6})
    (c₁ : G.neighborSet (P 1) = {L 0,L 2,L 5})
    (c₂ : G.neighborSet (P 2) = {L 0,L 1,L 4})
    (c₃ : G.neighborSet (P 3) = {L 0,L 3,L 6}) : Nonempty (G ≃g heawood) := by
  have force (i j k u v : Fin 7)
      (col : G.neighborSet (P i) = {L 0,L j,L k})
      (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v)
      (u₀ : P u ∉ G.neighborSet (L 0)) (uj : P u ∉ G.neighborSet (L j))
      (v₀ : P v ∉ G.neighborSet (L 0)) (vj : P v ∉ G.neighborSet (L j)) :
      G.neighborSet (L k) = {P i,P u,P v} := by
    have find (w) (iw : i ≠ w)
        (w₀ : P w ∉ G.neighborSet (L 0)) (wj : P w ∉ G.neighborSet (L j)) :
        G.Adj (L k) (P w) := by
      obtain ⟨z,hz,g⟩ := (second_ring b reg sq (P i) (Set.mem_toFinset.mpr (ps i))).2
        size (P w) (ps w) (ip.ne iw.symm)
      rw [← mem_neighborSet,col,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact (w₀ g).elim
      · exact (wj g).elim
      · exact g
    refine triple reg (ip.ne iu) (ip.ne iv) (ip.ne uv) ?_ (find u iu u₀ uj) (find v iv v₀ vj)
    rw [adj_comm,← mem_neighborSet,col]
    simp
  have r₄ := force 2 1 4 4 6 c₂ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₁,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₁,ip.eq_iff])
  have r₅ := force 1 2 5 5 6 c₁ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₂,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₂,ip.eq_iff])
  have r₆ := force 3 3 6 4 5 c₃ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₃,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₃,ip.eq_iff])
  refine table_iso b hn ip il ps lt ?_
  intro j
  fin_cases j
  · exact r₀
  · exact r₁
  · exact r₂
  · exact r₃
  · exact r₄
  · exact r₅
  · exact r₆

/- Pick a line with points a,b,c and a point p off the line. The three
lines joining p to a,b,c are distinct. Label the points from p and
the lines from the chosen line, using the same second-ring argument. -/
set_option maxHeartbeats 600000 in
lemma fourteen {s t : Set (Fin n)} (bip : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (hn : n = 14) : Nonempty (G ≃g heawood) := by
  obtain ⟨eq,bal⟩ := bip.card_eq_of_regular (by decide : 1 ≤ 3) reg
  have cs : s.toFinset.card = 7 := by omega
  have ct : t.toFinset.card = 7 := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < t.toFinset.card by omega)
  have wt := Set.mem_toFinset.mp hw
  obtain ⟨a,b,c,ab,ac,bc,line⟩ := Set.ncard_eq_three.mp (reg w)
  have wa : G.Adj w a := by rw [← mem_neighborSet,line]; simp
  have wb : G.Adj w b := by rw [← mem_neighborSet,line]; simp
  have wc : G.Adj w c := by rw [← mem_neighborSet,line]; simp
  have miss : ¬ s ⊆ G.neighborSet w := by
    intro sub
    have h := Set.ncard_le_ncard sub
    have card : s.ncard = 7 := by rw [← Set.coe_toFinset s, Set.ncard_coe_finset]; exact cs
    rw [reg,card] at h
    omega
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp miss
  have ring := (second_ring bip reg sq p (Set.mem_toFinset.mpr hp)).2 cs
  have pt {u} (e : G.Adj w u) : u ≠ p := fun h => np (h ▸ e)
  have join {u} (e : G.Adj w u) := ring u
    (isBipartiteWith_neighborSet_subset bip.symm wt e) (pt e)
  obtain ⟨x,px,xa⟩ := join wa
  obtain ⟨y,py,yb⟩ := join wb
  obtain ⟨z,pz,zc⟩ := join wc
  have off {u} (e : G.Adj p u) : u ≠ w := fun h => np (h ▸ e.symm)
  have diff {u v i j} (pu : G.Adj p u) (ui : G.Adj u i) (vj : G.Adj v j)
      (wi : G.Adj w i) (wj : G.Adj w j) (ij : i ≠ j) : u ≠ v := by
    rintro rfl
    exact ij ((Set.ncard_le_one (Set.toFinite _)).mp (sq _ _ (off pu)) i ⟨ui,wi⟩ j ⟨vj,wj⟩)
  obtain ⟨P,ip,ps,p₀,p₁,p₂,p₃,xr,yr,zr⟩ :=
    labels bip reg sq cs hp (diff px xa yb wa wb ab) (diff px xa zc wa wc ac)
      (diff py yb zc wb wc bc) px py pz (pt wa) (pt wb) (pt wc) xa yb zc
  obtain ⟨L,il,lt,l₀,l₁,l₂,l₃,br,ar,cr⟩ :=
    labels bip.symm reg sq ct wt ab.symm bc ac wb wa wc
      (off py) (off px) (off pz) yb.symm xa.symm zc.symm
  refine finish_labels bip reg sq hn cs ip il ps lt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [l₀,p₁,p₂,p₃,line]
  · rw [l₁,yr]
  · rw [l₂,xr]
  · rw [l₃,zr]
  · rw [p₁,ar]
  · rw [p₂,br]
  · rw [p₃,cr]

/-- On a six-cycle two distinct vertices with a common neighbor must
lie two steps apart. The square exclusion determines that neighbor. -/
lemma common_hex (c : G.Coloring (Fin 2))
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1)))
    {i j : Fin 6} (ne : i ≠ j) {x} (a : G.Adj (f i) x) (b : G.Adj (f j) x) :
    x = f (i+1) ∨ x = f (i-1) := by
  have back (k : Fin 6) : G.Adj (f k) (f (k-1)) := by
    simpa using (cyc (k-1)).symm
  have eq : c (f i) = c (f j) := by
    have := c.valid a
    have := c.valid b
    omega
  have unique := (Set.ncard_le_one (Set.toFinite _)).mp (sq _ _ (f.injective.ne ne)) x ⟨a,b⟩
  have cases : ∀ u v : Fin 6, u ≠ v → v = u+1 ∨ v = u-1 ∨ u+1 = v-1 ∨
      u-1 = v+1 ∨ u+1+1 = v-1 := by decide
  rcases cases i j ne with rfl | rfl | h | h | h
  · exact (c.valid (cyc i) eq).elim
  · exact (c.valid (back i) eq).elim
  · exact .inl (unique _ ⟨cyc i, by rw [h]; exact back j⟩)
  · exact .inr (unique _ ⟨back i, by rw [h]; exact cyc j⟩)
  · have e := c.valid (cyc i)
    have g := c.valid (cyc (i+1))
    rw [h] at g
    have := c.valid (back j)
    omega

/-- The cut of the cycle consists of six independent edges. -/
lemma hex_cut (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1)))
    (hs : S = Finset.univ.image f) :
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    (∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) := by
  have mem (i : Fin 6) : f i ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have out (x) (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard = 1 := by
    rw [hs] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have pair : G.neighborSet (f i) ∩ (S : Set (Fin n)) = {f (i+1),f (i-1)} := by
      ext y
      constructor
      · rintro ⟨e,hy⟩
        change y ∈ S at hy
        rw [hs] at hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        by_cases h : i = j+1
        · exact Or.inr (by rw [h,add_sub_cancel_right]; rfl)
        exact common_hex c sq f cyc h e (cyc j).symm
      · rintro (rfl | h)
        · exact ⟨cyc i,mem _⟩
        obtain rfl : y = f (i-1) := h
        exact ⟨by simpa using (cyc (i-1)).symm,mem _⟩
    have ne : ∀ i : Fin 6, i+1 ≠ i-1 := by decide
    have p := parts G S (f i)
    rw [pair, Set.ncard_pair (f.injective.ne (ne i)), reg] at p
    omega
  refine ⟨out,?_⟩
  intro x y z e g ey ez
  by_cases hx : x ∈ S
  · exact (Set.ncard_le_one (Set.toFinite _)).mp (out x hx).le
      y ⟨e,fun hy => ey (iff_of_true hx hy)⟩ z ⟨g,fun hz => ez (iff_of_true hx hz)⟩
  have hy : y ∈ S := Classical.byContradiction fun h => ey (iff_of_false hx h)
  have hz : z ∈ S := Classical.byContradiction fun h => ez (iff_of_false hx h)
  rw [hs] at hy hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  by_contra h
  rcases common_hex c sq f cyc (fun eq => h (congrArg f eq)) e.symm g.symm with rfl | rfl
  · exact hx (mem _)
  · exact hx (mem _)

/-- Outside a hexagon each color has three vertices on the cut.
Removing those leaves exactly n/2 - 6 vertices of each color. -/
lemma exterior (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (size : S.card = 6)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    {u v} (hu : u ∈ S) (hv : v ∈ S) (uv : G.Adj u v) :
    2 * (Sᶜ.filter (fun z => c z = i)).card + 6 = n ∧
    2 * (Sᶜ.filter (fun z => c z = i ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)).card + 12 = n := by
  let T := Sᶜ
  let A := T.filter fun z => c z = i
  let B := T.filter fun z => ¬ c z = i
  let d := fun x => (G.neighborSet x \ (T : Set (Fin n))).ncard
  have ha := partition_count reg T A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg T B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by have := c.valid e; omega
    simp [A,eq])
  rw [swap] at hb
  have tot : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = 6 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold d T
    rw [flip_cut,Finset.sum_congr rfl out]
    simp [size]
  have pos (x) (hx : x ∈ S) : ∃ y ∈ T, c x ≠ c y ∧ 1 ≤ d y := by
    obtain ⟨y,e,hy⟩ := Set.nonempty_of_ncard_ne_zero (show
      (G.neighborSet x \ (S : Set (Fin n))).ncard ≠ 0 by rw [out x hx]; decide)
    exact ⟨y,Finset.mem_compl.mpr hy,c.valid e,
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem
        ⟨G.adj_symm e,fun h => Finset.mem_compl.mp h hx⟩)⟩
  obtain ⟨y,hy,ny,dy⟩ := pos u hu
  obtain ⟨z,hz,nz,dz⟩ := pos v hv
  have ne := c.valid uv
  have both : 1 ≤ ∑ x ∈ A, d x ∧ 1 ≤ ∑ x ∈ B, d x := by
    have bound (X : Finset (Fin n)) (x) (hx : x ∈ X) (p : 1 ≤ d x) :
        1 ≤ ∑ a ∈ X, d a :=
      p.trans (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx)
    by_cases h : c y = i
    · exact ⟨bound A y (Finset.mem_filter.mpr ⟨hy,h⟩) dy,
        bound B z (Finset.mem_filter.mpr ⟨hz,by omega⟩) dz⟩
    · exact ⟨bound A z (Finset.mem_filter.mpr ⟨hz,by omega⟩) dz,
        bound B y (Finset.mem_filter.mpr ⟨hy,h⟩) dy⟩
  have ct : A.card + B.card + 6 = n := by
    rw [Finset.card_filter_add_card_filter_not,Finset.card_compl,Fintype.card_fin,size]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let free := fun x => ∀ y, G.Adj x y → y ∈ T
  have part := Finset.card_filter_add_card_filter_not (s := A) free
  have eq : (A.filter (fun x => ¬free x)).card = ∑ x ∈ A, d x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have xt : x ∈ T := (Finset.mem_filter.mp hx).1
    split
    next h =>
      have atMost : d x ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
        rintro a ⟨xa,na⟩ b ⟨xb,nb⟩
        exact indep xa xb (fun e => na (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
          (fun e => nb (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
      unfold free at h
      push Not at h
      obtain ⟨w,e,hw⟩ := h
      exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨e,hw⟩)) atMost
    next h =>
      have sub : G.neighborSet x ⊆ (T : Set (Fin n)) := not_not.mp h
      unfold d
      rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  change 2 * A.card + 6 = n ∧ 2 * (T.filter (fun z => c z = i ∧ free z)).card + 12 = n
  rw [← Finset.filter_filter]
  change 2 * A.card + 6 = n ∧ 2 * (A.filter free).card + 12 = n
  unfold d at *
  omega

/-- Two points have at least five neighbors and three have at least
six, by inclusion-exclusion. Neither can attain surplus two. -/
lemma sizes (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (non : U.Nonempty) (tight : V.card ≤ U.card + 2) :
    U.card = 1 ∨ 4 ≤ U.card := by
  have two (x y) (ne : x ≠ y) : 5 ≤ (G.neighborSet x ∪ G.neighborSet y).ncard := by
    have := sq x y ne
    have h := Set.ncard_union_add_ncard_inter (G.neighborSet x) (G.neighborSet y)
    rw [reg,reg] at h
    omega
  by_contra! h
  have := Finset.card_pos.mpr non
  have cases : U.card = 2 ∨ U.card = 3 := by omega
  rcases cases with a | a
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp a
    have sub : G.neighborSet x ∪ G.neighborSet y ⊆ (V : Set (Fin n)) :=
      Set.union_subset (fun _ e => all x (by simp) _ e) (fun _ e => all y (by simp) _ e)
    have bound := (two x y ne).trans (Set.ncard_le_ncard sub)
    rw [Set.ncard_coe_finset] at bound
    omega
  · obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp a
    have sub : (G.neighborSet x ∪ G.neighborSet y) ∪ G.neighborSet z ⊆ (V : Set (Fin n)) :=
      Set.union_subset (Set.union_subset (fun _ e => all x (by simp) _ e)
        (fun _ e => all y (by simp) _ e)) (fun _ e => all z (by simp) _ e)
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at bound
    have le := Set.ncard_union_add_ncard_inter (G.neighborSet x ∪ G.neighborSet y) (G.neighborSet z)
    rw [Set.union_inter_distrib_right,reg] at le
    have := (Set.ncard_union_le _ _).trans (Nat.add_le_add (sq x z xz) (sq y z yz))
    have := two x y xy
    omega

/-- Two opposite-color sets with no edge between them must leave room
for at least two extra neighbors on each side. At equality the two
neighborhoods are determined by the sets. -/
lemma tight_side (c : G.Coloring (Fin 2)) (i j : Fin 2) (ij : i ≠ j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (st : S.card + 6 = n) (half : 2 * (S.filter (fun z => c z = j)).card + 6 = n)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y = j)
    (sub : U ⊆ S) (vs : V ⊆ S) (non : U.Nonempty)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (anti : ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y)
    (ge : n ≤ 2 * (U.card + V.card) + 10) :
    n = 2 * (U.card + V.card) + 10 ∧ (U.card = 1 ∨ 4 ≤ U.card) ∧
      (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).ncard = U.card + 2 := by
  let N := (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).toFinset
  have adj (x) (hx : x ∈ U) (y) (e : G.Adj x y) : y ∈ N :=
    Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,e⟩⟩)
  have link (y) (hy : y ∈ N) : ∃ x ∈ U, G.Adj x y := by
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp hy)
    obtain ⟨hx,e⟩ := Set.mem_iUnion.mp h
    exact ⟨x,hx,e⟩
  have ns : N ⊆ S := by
    intro y hy
    obtain ⟨x,hx,e⟩ := link y hy
    exact free x hx y e
  have col (y) (hy : y ∈ N) : c y ≠ i := by
    obtain ⟨x,hx,e⟩ := link y hy
    exact fun eq => c.valid e ((one x hx).trans eq.symm)
  have m := Finset.card_le_card (Finset.union_subset sub ns)
  have low := gain c i reg big one col adj non (by omega)
  have dj : Disjoint N V := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hv
    obtain ⟨x,hx,e⟩ := link y hy
    exact anti x hx y hv e
  have inc : N ∪ V ⊆ S.filter (fun z => c z = j) := by
    refine Finset.union_subset ?_ (fun y h => Finset.mem_filter.mpr ⟨vs h,other y h⟩)
    exact fun y h => Finset.mem_filter.mpr ⟨ns h,by have := col y h; omega⟩
  have high := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dj] at high
  refine ⟨by omega,sizes reg sq adj non (by omega),?_⟩
  have eq : N.card = U.card + 2 := by omega
  rw [← eq,← Set.ncard_coe_finset,Set.coe_toFinset]

/-- In a counterexample every six-cycle must exhibit this extremal
obstruction. A failure of Hall on one residual color gives X. Take
Z to be all vertices of the other residual color missed by X. -/
lemma obstruction (c : G.Coloring (Fin 2)) (large : 18 ≤ n)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1))) :
    ∃ X Z : Finset (Fin n),
      n = 2 * (X.card + Z.card) + 10 ∧
      (X.card = 1 ∨ 4 ≤ X.card) ∧ (Z.card = 1 ∨ 4 ≤ Z.card) ∧
      (∀ x ∈ X ∪ Z, ∀ k, x ≠ f k ∧ ¬ G.Adj x (f k)) ∧
      (∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z) ∧
      (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2 ∧
      (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2 := by
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨out,indep⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have counts (i) := exterior c i reg size out indep (mem 0) (mem (0+1)) (cyc 0)
  have st : Sᶜ.card + 6 = n := by rw [Finset.card_compl,Fintype.card_fin,size]; omega
  by_contra no
  apply no_extension reg tf (S := S) (by omega) (by omega)
  refine extend_cut ⟨c⟩ c indep ?_
  rintro T (rfl | rfl) i X Y one sub free keep
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have inc : G.neighborSet x ⊆ (S : Set (Fin n)) := fun y e => free x hx y e
      have p := out x (sub hx)
      rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty] at p
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · by_contra! fail
    obtain ⟨j,hj⟩ := exists_ne i
    let R := fun k => Sᶜ.filter (fun z => c z = k ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)
    have bal (k) : 2 * (R k).card + 12 = n := (counts k).2
    have xi : X ⊆ R i := fun x hx => Finset.mem_filter.mpr ⟨sub hx,one x hx,free x hx⟩
    let Z := R j \ Y
    have low : (R j).card ≤ Z.card + Y.card := by
      have inc : R j ⊆ Z ∪ Y := by
        intro z hz
        by_cases h : z ∈ Y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
      exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have high := Finset.card_le_card xi
    have := bal i
    have := bal j
    have ge : n ≤ 2 * (X.card + Z.card) + 10 := by omega
    have prop (z) (hz : z ∈ Z) := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have zs : Z ⊆ Sᶜ := fun z hz => (prop z hz).1
    have other (z) (hz : z ∈ Z) : c z = j := (prop z hz).2.1
    have rest (z) (hz : z ∈ Z) : ∀ w, G.Adj z w → w ∈ Sᶜ := (prop z hz).2.2
    have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) : ¬ G.Adj x z :=
      fun e => (Finset.mem_sdiff.mp hz).2 (keep x hx z e (rest z hz))
    obtain ⟨eq,a,p⟩ := tight_side c i j hj.symm reg sq big st (counts j).1 one other
      sub zs (Finset.card_pos.mp (by omega)) free anti ge
    obtain ⟨_,b,q⟩ := tight_side c j i hj reg sq big st (counts i).1 other one
      zs sub (Finset.card_pos.mp (by omega)) rest (fun z hz x hx e => anti x hx z hz e.symm)
      (by omega)
    apply no
    refine ⟨X,Z,eq,a,b,?_,?_,p,q⟩
    · intro x hx k
      have far : x ∈ Sᶜ ∧ ∀ w, G.Adj x w → w ∈ Sᶜ := by
        rcases Finset.mem_union.mp hx with h | h
        · exact ⟨sub h,free x h⟩
        · exact ⟨zs h,rest x h⟩
      exact ⟨fun h => Finset.mem_compl.mp far.1 (h.symm ▸ mem k),
        fun e => Finset.mem_compl.mp (far.2 _ e) (mem k)⟩
    · intro x hx z hz
      exact ⟨by rw [one x hx,other z hz]; exact hj.symm,anti x hx z hz⟩

lemma make_hex {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    {v a x w y d} (va : G.Adj v a) (ax : G.Adj a x) (xw : G.Adj x w)
    (wy : G.Adj w y) (yd : G.Adj y d) (dv : G.Adj d v)
    (hv : v ∈ s) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (aw : a ≠ w) (ad : a ≠ d) (wd : w ≠ d) :
    ∃ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) ∧
      f 0 = v ∧ f 1 = a ∧ f 2 = x ∧ f 3 = w ∧ f 4 = y ∧ f 5 = d := by
  have ha := isBipartiteWith_neighborSet_subset b hv va
  have hx := isBipartiteWith_neighborSet_subset b.symm ha ax
  have hw := isBipartiteWith_neighborSet_subset b hx xw
  have hy := isBipartiteWith_neighborSet_subset b.symm hw wy
  have hd := isBipartiteWith_neighborSet_subset b hy yd
  have ne {i j} (hi : i ∈ s) (hj : j ∈ t) : i ≠ j :=
    fun h => Set.disjoint_left.mp b.disjoint hi (h.symm ▸ hj)
  let f : Fin 6 → Fin n := ![v,a,x,w,y,d]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, vx, vy, xy, aw, ad, wd, Ne.symm vx, Ne.symm vy, Ne.symm xy,
        Ne.symm aw, Ne.symm ad, Ne.symm wd, ne hv ha, ne hv hw, ne hv hd,
        ne hx ha, ne hx hw, ne hx hd, ne hy ha, ne hy hw, ne hy hd,
        (ne hv ha).symm, (ne hv hw).symm, (ne hv hd).symm, (ne hx ha).symm,
        (ne hx hw).symm, (ne hx hd).symm, (ne hy ha).symm, (ne hy hw).symm,
        (ne hy hd).symm]
  refine ⟨⟨f,inj⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact va
  · exact ax
  · exact xw
  · exact wy
  · exact yd
  · exact dv

/-- Below order 30 the six second neighbors cannot all give disjoint
pairs of third neighbors outside the first ring. A collision produces
a hexagon. -/
lemma below_thirty {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (v) (hv : v ∈ s) (h : n < 30) :
    ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1)) := by
  by_contra no
  let R := (G.neighborFinset v).biUnion fun a => (G.neighborFinset a).erase v
  let P := fun x => G.neighborFinset x \ G.neighborFinset v
  have link (x) (hx : x ∈ R) : x ≠ v ∧ ∃ a, G.Adj v a ∧ G.Adj a x := by
    obtain ⟨a,ha,e⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne,g⟩ := Finset.mem_erase.mp e
    exact ⟨ne,a,(G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp g⟩
  have edge {w x} (hw : w ∈ P x) : G.Adj x w ∧ ¬ G.Adj v w := by
    simpa [P] using hw
  have dj : (R : Set (Fin n)).PairwiseDisjoint P := by
    intro x hx y hy xy
    refine Finset.disjoint_left.mpr ?_
    intro w wx wy
    obtain ⟨nx,a,va,ax⟩ := link x hx
    obtain ⟨ny,d,vd,dy⟩ := link y hy
    obtain ⟨xw,vw⟩ := edge wx
    have yw := (edge wy).1
    have aw : a ≠ w := fun e => vw (e ▸ va)
    have wd : w ≠ d := fun e => vw (e.symm ▸ vd)
    have ad : a ≠ d := by
      rintro rfl
      exact aw ((Set.ncard_le_one (Set.toFinite _)).mp (sq x y xy)
        a ⟨ax.symm,dy.symm⟩ w ⟨xw,yw⟩)
    obtain ⟨f,hf,_⟩ := make_hex b va ax xw yw.symm dy.symm vd.symm hv nx.symm ny.symm xy aw ad wd
    exact no ⟨f,hf⟩
  have size : R.card = 6 := ring_size reg sq v
  have low : 12 ≤ (R.biUnion P).card := by
    rw [Finset.card_biUnion dj]
    calc
      12 = ∑ _x ∈ R, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        have le := sq x v (link x hx).1
        have ct := parts G (G.neighborFinset v) x
        rw [coe_neighborFinset,reg] at ct
        unfold P
        rw [← Set.ncard_coe_finset,Finset.coe_sdiff,coe_neighborFinset,coe_neighborFinset]
        omega
  have sub : R.biUnion P ⊆ t.toFinset \ G.neighborFinset v := by
    intro w hw
    obtain ⟨x,hx,p⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_,a,va,ax⟩ := link x hx
    have ha := isBipartiteWith_neighborSet_subset b hv va
    have xs := isBipartiteWith_neighborSet_subset b.symm ha ax
    exact Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr
      (isBipartiteWith_neighborSet_subset b xs (edge p).1),(Finset.mem_sdiff.mp p).2⟩
  have inc : G.neighborFinset v ⊆ t.toFinset := fun w hw =>
    Set.mem_toFinset.mpr (isBipartiteWith_neighborSet_subset b hv ((G.mem_neighborFinset _ _).mp hw))
  have hi := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset inc,degree_fin reg] at hi
  obtain ⟨eq,bal⟩ := b.card_eq_of_regular (by decide : 1 ≤ 3) reg
  omega

lemma unique_common
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    {x y a b} (ne : x ≠ y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).mp (sq x y ne) a ⟨xa,ya⟩ b ⟨xb,yb⟩

/-- At order 22, if five points meet only seven lines, any other
point meets at most one of those lines. Otherwise three of the four
remaining lines would have at most five neighbors. -/
lemma thin (c : G.Coloring (Fin 2)) (i : Fin 2) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (cu : U.card = 5) (cv : V.card = 7)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y ≠ i)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    {x a b} (nx : x ∉ U) (ha : a ∈ V) (hb : b ∈ V) (xa : G.Adj x a) (xb : G.Adj x b) :
    a = b := by
  by_contra ab
  let A := Finset.univ.filter (fun z => c z = i)
  let B := Finset.univ.filter (fun z => ¬c z = i)
  have col {z w} (h : c z ≠ i) (e : G.Adj z w) : c w = i := by
    have := c.valid e
    omega
  have bal : G.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) := by
    constructor
    · exact Set.disjoint_left.mpr fun _ h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
    · intro z w e
      by_cases h : c z = i
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hw => c.valid e (h.trans hw.symm)⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,col h e⟩⟩
  obtain ⟨eq,ct⟩ := bal.card_eq_of_regular (by decide : 1 ≤ 3) reg
  simp only [Finset.toFinset_coe] at eq ct
  have us : insert x U ⊆ A := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact col (other a ha) xa.symm
    · exact one z hz
  have vs : V ⊆ B := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,other z hz⟩
  let T := A \ insert x U
  have ts : T.card = 5 := by
    unfold T
    rw [Finset.card_sdiff_of_subset us,Finset.card_insert_of_notMem nx]
    omega
  obtain ⟨z,hz,_⟩ := third reg ab xa xb
  let W := (B \ V).erase z
  have ws : 3 ≤ W.card ∧ W.card ≤ 4 := by
    have small : (B \ V).card = 4 := by rw [Finset.card_sdiff_of_subset vs]; omega
    unfold W
    by_cases h : z ∈ B \ V
    · rw [Finset.card_erase_of_mem h,small]; decide
    · rw [Finset.erase_eq_of_notMem h,small]; decide
  have inc (w) (hw : w ∈ W) (p) (e : G.Adj w p) : p ∈ T := by
    obtain ⟨nz,h⟩ := Finset.mem_erase.mp hw
    obtain ⟨bw,nv⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,col (Finset.mem_filter.mp bw).2 e⟩,?_⟩
    intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have he : w ∈ G.neighborSet p := e.symm
      rw [hz] at he
      rcases he with rfl | rfl | he
      · exact nv ha
      · exact nv hb
      · exact nz he
    · exact nv (all p hp w e.symm)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  by_cases k : W.card = 3
  · have := sizes reg sq inc ⟨w,hw⟩ (by omega)
    omega
  · have m := Finset.card_erase_of_mem hw
    have := sizes reg sq (U := W.erase w) (V := T)
      (fun p hp => inc p (Finset.mem_erase.mp hp).2) (Finset.card_pos.mp (by omega)) (by omega)
    omega

/-- Five points on seven lines give a line L through three of them.
The other points are d and e. Each of the lines through d meets L,
and at least two of them miss e. -/
lemma frame (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (cu : U.card = 5) (cv : V.card = 7)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) :
    ∃ L d e P Q R, d ∈ U ∧ d ≠ e ∧ ¬ G.Adj d L ∧
      (∀ x, G.Adj L x → x ∈ U) ∧ (∀ x ∈ U, G.Adj L x ∨ x = d ∨ x = e) ∧
      P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ G.Adj d P ∧ G.Adj d Q ∧ G.Adj d R ∧
      ¬ G.Adj e Q ∧ ¬ G.Adj e R ∧
      ∀ w, G.Adj d w → ∃ x, G.Adj L x ∧ G.Adj w x := by
  have full : ∃ L ∈ V, G.neighborFinset L ⊆ U := by
    by_contra! h
    have low : (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = 15 := by
      have eq (x) (hx : x ∈ U) : (G.neighborSet x ∩ (V : Set (Fin n))).ncard = 3 := by
        have sub : G.neighborSet x ⊆ (V : Set (Fin n)) := fun y e => all x hx y e
        rw [Set.inter_eq_self_of_subset_left sub,reg]
      rw [Finset.sum_congr rfl eq,Finset.sum_const,cu]
      rfl
    rw [swap] at low
    have high : (∑ y ∈ V, (G.neighborSet y ∩ (U : Set (Fin n))).ncard) ≤ ∑ _y ∈ V, (2 : ℕ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have p := parts G U y
      rw [reg] at p
      obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp (h y hy)
      have := Set.ncard_ne_zero_of_mem (s := G.neighborSet y \ (U : Set (Fin n)))
        (a := x) ⟨(G.mem_neighborFinset _ _).mp hx,nx⟩
      omega
    rw [low,Finset.sum_const,cv] at high
    exact (by decide : ¬ 15 ≤ 7 • (2 : ℕ)) high
  obtain ⟨L,hL,inc⟩ := full
  have diff : (U \ G.neighborFinset L).card = 2 := by
    rw [Finset.card_sdiff_of_subset inc,cu,degree_fin reg]
  obtain ⟨d,e,de,eq⟩ := Finset.card_eq_two.mp diff
  have hd : d ∈ U \ G.neighborFinset L := by simp [eq]
  obtain ⟨du,nd⟩ := Finset.mem_sdiff.mp hd
  rw [mem_neighborFinset] at nd
  let W := G.neighborFinset d \ G.neighborFinset e
  have low : 1 < W.card := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset d) (G.neighborFinset e)
    rw [degree_fin reg] at h
    have m := sq d e de
    rw [← Set.ncard_coe_finset (G.neighborFinset d ∩ G.neighborFinset e), Finset.coe_inter, coe_neighborFinset, coe_neighborFinset] at h
    unfold W
    omega
  obtain ⟨Q,hq,R,hr,qr⟩ := Finset.one_lt_card.mp low
  simp only [W,Finset.mem_sdiff,mem_neighborFinset] at hq hr
  obtain ⟨P,hp,dp⟩ := third reg qr hq.1 hr.1
  have dist : P ≠ Q ∧ P ≠ R ∧ Q ≠ R := by
    have sz := reg d
    rw [hp] at sz
    refine ⟨?_,?_,qr⟩
    · rintro rfl
      have eq : ({P,R,P} : Set (Fin n)) = {P,R} := by ext; simp; tauto
      rw [eq,Set.ncard_pair qr] at sz
      omega
    · rintro rfl
      simp [Set.ncard_pair qr] at sz
  refine ⟨L,d,e,P,Q,R,du,de,fun h => nd h.symm,
    fun x h => inc ((G.mem_neighborFinset _ _).mpr h),?_,dist.1,dist.2.1,qr,
    dp,hq.1,hr.1,hq.2,hr.2,?_⟩
  · intro x hx
    by_cases h : G.Adj L x
    · exact .inl h
    have m : x ∈ U \ G.neighborFinset L := Finset.mem_sdiff.mpr ⟨hx,by simpa using h⟩
    rw [eq] at m
    exact .inr (by simpa using m)
  · let T := (G.neighborFinset L).biUnion fun x => (G.neighborFinset x).erase L
    have sub : T ⊆ V.erase L := by
      intro y hy
      obtain ⟨x,hx,g⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨ne,j⟩ := Finset.mem_erase.mp g
      exact Finset.mem_erase.mpr ⟨ne,all x (inc hx) y ((G.mem_neighborFinset _ _).mp j)⟩
    have eqT := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_erase_of_mem hL,cv]; exact (ring_size reg sq L).symm.le)
    intro w dw
    have hw : w ∈ T := by
      rw [eqT]
      exact Finset.mem_erase.mpr ⟨fun h => nd (h ▸ dw.symm),all d du w dw⟩
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hw
    exact ⟨x,(G.mem_neighborFinset _ _).mp hx,
      ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h).2).symm⟩

/-- At order 22 a singleton opposite a set of five must meet every
boundary vertex of the opposite color, by equality in the count 3+5=8. -/
lemma singleton_boundary (c : G.Coloring (Fin 2)) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ct : ∀ i, 2 * (Sᶜ.filter (fun z => c z = i)).card + 6 = n)
    (five : U.card = 5) {x} (free : ∀ y, G.Adj x y → y ∈ Sᶜ)
    (sub : U ⊆ Sᶜ) (far : ∀ z ∈ U, ∀ w, G.Adj z w → w ∈ Sᶜ)
    (sep : ∀ z ∈ U, c x ≠ c z ∧ ¬ G.Adj x z) :
    ∀ v ∈ S, c v = c x → ∀ w, G.Adj v w → w ∉ S → G.Adj x w := by
  obtain ⟨i,hi⟩ := exists_ne (c x)
  let A := Sᶜ.filter (fun z => c z = i)
  have size : A.card = 8 := by have h := ct i; unfold A; omega
  have dj : Disjoint U (G.neighborFinset x) := Finset.disjoint_left.mpr
    fun z hz g => (sep z hz).2 ((G.mem_neighborFinset _ _).mp g)
  have inc : U ∪ G.neighborFinset x ⊆ A := by
    refine Finset.union_subset ?_ ?_
    · exact fun z hz => Finset.mem_filter.mpr ⟨sub hz,by have := (sep z hz).1; omega⟩
    · intro z hz
      have g := (G.mem_neighborFinset _ _).mp hz
      exact Finset.mem_filter.mpr ⟨free z g,by have := c.valid g; omega⟩
  have eq := Finset.eq_of_subset_of_card_le inc (by
    rw [size,Finset.card_union_of_disjoint dj,five,degree_fin reg])
  intro v hv col w vw hw
  have h : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,by have := c.valid vw; omega⟩
  rw [← eq] at h
  exact (G.mem_neighborFinset _ _).mp ((Finset.mem_union.mp h).resolve_left
    (fun hu => Finset.mem_compl.mp (far w hu v vw.symm) hv))

lemma point_boundary (c : G.Coloring (Fin 2)) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1))) :
    ∃ x, x ∉ Finset.univ.image f ∧
      (∀ v ∈ Finset.univ.image f, ¬ G.Adj x v) ∧
      (∀ v ∈ Finset.univ.image f, c v = c x →
        ∀ w, G.Adj v w → w ∉ Finset.univ.image f → G.Adj x w) := by
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨out,indep⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have counts (i) := exterior c i reg size out indep (mem 0) (mem (0+1)) (cyc 0)
  obtain ⟨X,Z,eq,sx,sz,far,anti,_⟩ := obstruction c (by omega) reg tf sq big f cyc
  have ext (x) (hx : x ∈ X ∪ Z) : x ∉ S ∧ ∀ v ∈ S, ¬ G.Adj x v := by
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (far _ hx k).1 rfl
    · intro v hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact (far _ hx k).2
  have free (x) (hx : x ∈ X ∪ Z) (y) (e : G.Adj x y) : y ∈ Sᶜ :=
    Finset.mem_compl.mpr (fun k => (ext x hx).2 y k e)
  have left (x) (hx : x ∈ X) := Finset.mem_union_left Z hx
  have right (z) (hz : z ∈ Z) := Finset.mem_union_right X hz
  have ct (i) := (counts i).1
  by_cases h : Z.card = 5
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have a := ext x (left x hx)
    exact ⟨x,a.1,a.2,singleton_boundary c order reg ct h (free x (left x hx))
      (fun z hz => Finset.mem_compl.mpr (ext z (right z hz)).1)
      (fun z hz => free z (right z hz)) (anti x hx)⟩
  · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have a := ext z (right z hz)
    exact ⟨z,a.1,a.2,singleton_boundary c order reg ct (U := X) (by omega) (free z (right z hz))
      (fun x hx => Finset.mem_compl.mpr (ext x (left x hx)).1)
      (fun x hx => free x (left x hx))
      (fun x hx => ⟨(anti x hx z hz).1.symm,fun e => (anti x hx z hz).2 e.symm⟩)⟩

lemma frame_cycle (bip : G.IsBipartite)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    {d L P Q a b} (nd : ¬ G.Adj d L) (pq : P ≠ Q)
    (dp : G.Adj d P) (dq : G.Adj d Q)
    (la : G.Adj L a) (pa : G.Adj P a) (lb : G.Adj L b) (qb : G.Adj Q b) :
    ∃ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) ∧
      f 0 = d ∧ f 1 = P ∧ f 2 = a ∧ f 3 = L ∧ f 4 = b ∧ f 5 = Q := by
  obtain ⟨s,t,h⟩ := bip.exists_isBipartiteWith
  have side : ∃ A B, G.IsBipartiteWith A B ∧ d ∈ A := by
    rcases h.mem_of_adj dp with u | u
    · exact ⟨s,t,h,u.1⟩
    · exact ⟨t,s,h.symm,u.1⟩
  obtain ⟨A,B,g,hd⟩ := side
  have da : d ≠ a := fun e => nd (e.symm ▸ la.symm)
  have db : d ≠ b := fun e => nd (e.symm ▸ lb.symm)
  have ab : a ≠ b := by
    rintro rfl
    exact pq (unique_common sq da dp pa.symm dq qb.symm)
  exact make_hex g dp pa la.symm lb qb.symm dq.symm hd da db ab
    (fun e => nd (e ▸ dp)) pq (fun e => nd (e.symm ▸ dq))

/-- If two neighbors are on the cycle, the third must be outside. -/
lemma third_out (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    {x p q r} (hx : x ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (xp : G.Adj x p) (xq : G.Adj x q) (xr : G.Adj x r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : r ∉ S := by
  intro hr
  have sub : G.neighborSet x ⊆ (S : Set (Fin n)) := by
    rw [triple reg pq pr qr xp xq xr]
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h := out x hx
  rw [Set.sdiff_eq_empty.mpr sub,Set.ncard_empty] at h
  omega

/- Use a new hexagon on d, two of the three points on L and their
joining lines. A singleton on the point side would have to be e, but
e misses R. A singleton on the line side would meet both L and Q via
their outside neighbors, violating thinness at the latter neighbor. -/
set_option maxHeartbeats 600000 in
lemma no_five (c : G.Coloring (Fin 2)) (i : Fin 2) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (cu : U.card = 5) (one : ∀ x ∈ U, c x = i)
    (tight : (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).ncard = U.card + 2) : False := by
  let V := (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).toFinset
  have cv : V.card = 7 := by
    unfold V
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,tight,cu]
  have all (x) (hx : x ∈ U) (y) (e : G.Adj x y) : y ∈ V :=
    Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,e⟩⟩)
  have other (y) (hy : y ∈ V) : c y ≠ i := by
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp hy)
    obtain ⟨hx,e⟩ := Set.mem_iUnion.mp h
    exact fun eq => c.valid (show G.Adj x y from e) ((one x hx).trans eq.symm)
  obtain ⟨L,d,e,P,Q,R,du,_,nd,inc,cover,pq,pr,qr,dp,dq,dr,nq,nr,link⟩ := frame reg sq cu cv all
  obtain ⟨a,la,pa⟩ := link P dp
  obtain ⟨b,lb,qb⟩ := link Q dq
  obtain ⟨f,cyc,fd,fp,fa,fl,fb,fq⟩ := frame_cycle ⟨c⟩ sq nd pq dp dq la pa lb qb
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have md : d ∈ S := fd ▸ mem 0
  have mp : P ∈ S := fp ▸ mem 1
  have ma : a ∈ S := fa ▸ mem 2
  have ml : L ∈ S := fl ▸ mem 3
  have mb : b ∈ S := fb ▸ mem 4
  have mq : Q ∈ S := fq ▸ mem 5
  obtain ⟨out,_⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have spare (v) (hv : v ∈ S) : ∃ w, G.Adj v w ∧ w ∉ S :=
    Set.nonempty_of_ncard_ne_zero (show
      (G.neighborSet v \ (S : Set (Fin n))).ncard ≠ 0 by rw [out v hv]; decide)
  obtain ⟨x,_,far,hit⟩ := point_boundary c order reg tf sq big f cyc
  have unique {z y w} (nz : z ∉ U) (hy : y ∈ V) (hw : w ∈ V) (zy : G.Adj z y) (zw : G.Adj z w) :=
    thin c i order reg sq cu cv one other all nz hy hw zy zw
  by_cases col : c d = c x
  · have rx := hit d md col R dr (third_out reg out md mp mq dp dq dr pq pr qr)
    obtain ⟨w,aw,nw⟩ := spare a ma
    have ax : c a = c x := (one a (inc a la)).trans ((one d du).symm.trans col)
    have wx := hit a ma ax w aw nw
    have xu : x ∈ U := by
      by_contra nx
      have rw' := unique nx (all d du R dr) (all a (inc a la) w aw) rx wx
      have ra : G.Adj a R := rw'.symm ▸ aw
      have da : d ≠ a := fun h => nd (h.symm ▸ la.symm)
      exact pr (unique_common sq da dp pa.symm dr ra)
    rcases cover x xu with h | rfl | rfl
    · exact far L ml h.symm
    · exact far P mp dp
    · exact nr rx
  · have lx : c L = c x := by
      have := other L (all a (inc a la) L la.symm)
      have := one d du
      omega
    have qx : c Q = c x := by have := c.valid dq; omega
    obtain ⟨z,lz,nz⟩ := spare L ml
    obtain ⟨w,qw,nw⟩ := spare Q mq
    have xz := hit L ml lx z lz nz
    have xw := hit Q mq qx w qw nw
    have nu : w ∉ U := by
      intro wu
      rcases cover w wu with h | rfl | rfl
      · have lq : L ≠ Q := fun he => nd (he.symm ▸ dq)
        exact nw ((unique_common sq lq h qw lb qb).symm ▸ mb)
      · exact nw md
      · exact nq qw.symm
    have eq := unique nu (all z (inc z lz) x xz.symm) (all d du Q dq) xw.symm qw.symm
    exact far d md (eq.symm ▸ dq.symm)

end FourCut

namespace OMA.R_arxiv_2504_12095_R1_H2_R1_H3_R1
open SimpleGraph OMA.S_arxiv_2504_12095

/-- At larger orders force a six-cycle. Indices on Fin 6 wrap around. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 30 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))

/-- Find a disconnected 2-factor in the remaining hexagon case.
Every hexagon has two nonadjacent sets of opposite colors outside its
closed neighborhood, both attaining the minimum neighborhood surplus. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 26 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    ∀ c : G.Coloring (Fin 2),
    (∀ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) →
      ∃ X Z : Finset (Fin n),
        n = 2 * (X.card + Z.card) + 10 ∧
        (X.card = 1 ∨ 4 ≤ X.card) ∧ (Z.card = 1 ∨ 4 ≤ Z.card) ∧
        (∀ x ∈ X ∪ Z, ∀ k, x ≠ f k ∧ ¬ G.Adj x (f k)) ∧
        (∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z) ∧
        (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2 ∧
        (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2) →
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Connected

theorem main : H1 → H2 → OMA.R_arxiv_2504_12095_R1_H2_R1.H3 := by
  classical
  intro force splitHex n G hn bip reg tf big
  by_cases small : n ≤ 6
  · exact Or.inl (FourCut.six bip reg small (by omega))
  have strong := FourCut.strong_cut bip reg tf big
  have sq := FourCut.square_free reg (by omega) strong
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  have bal := (b.card_eq_of_regular (by decide : 1 ≤ 3) reg).2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  have bound := (FourCut.second_ring b reg sq v hv).1
  by_cases h : n = 14
  · exact Or.inr (FourCut.fourteen b reg sq h)
  have large : 18 ≤ n := by omega
  have hex : ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1)) := by
    by_cases h : n < 30
    · exact FourCut.below_thirty b reg sq v (Set.mem_toFinset.mp hv) h
    · exact force n G (by omega) hn bip reg tf sq strong
  obtain ⟨c⟩ := bip
  have blocked := FourCut.obstruction c large reg tf sq big
  have larger : 26 ≤ n := by
    obtain ⟨f,hf⟩ := hex
    obtain ⟨X,Z,eq,hx,hz,_,anti,tx,tz⟩ := blocked f hf
    by_contra! h
    have order : n = 22 := by omega
    obtain ⟨x,xx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    obtain ⟨z,zz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    by_cases k : X.card = 5
    · refine FourCut.no_five c (c x) order reg tf sq big k ?_ tx
      intro y hy
      have := (anti x xx z zz).1
      have := (anti y hy z zz).1
      omega
    · refine FourCut.no_five c (c z) order reg tf sq big (U := Z) (by omega) ?_ tz
      intro y hy
      have := (anti x xx z zz).1
      have := (anti x xx y hy).1
      omega
  obtain ⟨F,sub,d,dis⟩ := splitHex n G larger hn ⟨c⟩ reg sq strong hex c blocked
  have rd : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  exact (dis (tf.2 F sub (by convert rd))).elim
end OMA.R_arxiv_2504_12095_R1_H2_R1_H3_R1
