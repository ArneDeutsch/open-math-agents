import OMAReductions.R_arxiv_2504_12095_R1_H2_R1

-- Credit: @ArneDeutsch
/-!
Decomposition at a nontrivial three-edge cut, following the matching
argument of Gorsky, Johanni and Wiederrecht, Lemma 2.5
(https://arxiv.org/abs/2408.08128).

Contract the opposite shore to a marker. A factor at the marker chooses
two ports. Match them by a factor in the original graph and replace just
the inside of the shore. Connectivity descends by projecting walks.
Finally undo the two contractions by pairing the markers' neighbors.

The matching and parity arguments use the Lean proof by @bigdegenenergy
https://github.com/lefttosolve2/open-math-agents/blob/5e36384ee107d24c3721165d207e6a753dc0fbdf/proofs/arxiv-2504.12095.R1.H1.lean
-/

namespace CapCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
open OMA.R_arxiv_2504_12095_R1 (ncard_neighborSet_eq_degree)
variable {n l r : ℕ} {S T : Finset (Fin n)} {G F : SimpleGraph (Fin n)}

noncomputable def between (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard

noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard

lemma between_sum (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    between G S T = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

lemma between_swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    between G S T = between G T S := by
  rw [between_sum, between_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl

lemma cut_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G S = between G S Sᶜ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.coe_compl]; rfl

lemma flip (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : cut G Sᶜ = cut G S := by
  rw [cut_eq, cut_eq, compl_compl, between_swap]

lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

lemma degree_sum (reg : ∀ x, (G.neighborSet x).ncard = 3) (S : Finset (Fin n)) :
    cut G S + between G S S = S.card * 3 := by
  unfold cut between
  rw [← Finset.sum_add_distrib]
  simp_rw [parts, reg]
  simp

/-- If two cut edges meet at x, moving x to the other shore gives a
nonempty proper cut of size at most two, contradicting the cut bound. -/
lemma unique_out (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (sz : 2 ≤ S.card) (hc : cut G S = 3) {x : Fin n}
    (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let D := S.erase x
  have ds : D.card + 1 = S.card := Finset.card_erase_add_one hx
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have nx : x ∉ D := Finset.notMem_erase _ _
  have low : 3 ≤ cut G D := by
    by_contra! h
    exact (ne_of_lt h) (TourCuts.small_cut G (le_refl 3) bip reg tf D a x ha nx h.le).1
  have expand (T : Finset (Fin n)) :
      between G S T = between G D T + (G.neighborSet x ∩ (T : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (D : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, D, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := degree_sum reg S
  rw [expand S, between_swap G D S, expand D, ex] at h
  have := degree_sum reg D
  have p := parts G S x
  rw [reg] at p
  omega

def ports (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Set (Fin n) :=
  {x | x ∈ S ∧ ∃ y, y ∉ S ∧ G.Adj x y}

lemma ports_card (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    (ports G S).ncard = cut G S := by
  have he : ports G S = ↑(S.filter fun x => ∃ y, y ∉ S ∧ G.Adj x y) := by
    ext; simp [ports]
  rw [he, Set.ncard_coe_finset, Finset.card_filter, cut]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := hu x hx
  have pos : 0 < (G.neighborSet x \ (S : Set (Fin n))).ncard ↔ ∃ y, y ∉ S ∧ G.Adj x y := by
    rw [Set.ncard_pos]
    exact ⟨fun ⟨y,e,b⟩ => ⟨y,b,e⟩, fun ⟨y,b,e⟩ => ⟨y,e,b⟩⟩
  split
  · next hp => have := pos.mpr hp; omega
  · next hp => have := mt pos.mp hp; omega

/-- The marker is the image of the whole complement of the shore. -/
structure Side (S : Finset (Fin n)) (l : ℕ) where
  q : Fin n → Fin l
  p : Fin l
  out : ∀ x, q x = p ↔ x ∉ S
  inj : ∀ {x y}, x ∈ S → q x = q y → x = y
  cover : ∀ z, z ≠ p → ∃ x ∈ S, q x = z

noncomputable def side (S : Finset (Fin n)) : Side S (S.card + 1) := by
  let e : Option S ≃ Fin (S.card + 1) := Fintype.equivFinOfCardEq (by simp)
  let f := fun x : Fin n => if h : x ∈ S then some (⟨x,h⟩ : S) else none
  refine ⟨fun x => e (f x), e none, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ S <;> simp [f,h]
  · intro x y hx eq
    have := e.injective eq
    by_cases hy : y ∈ S <;> simp [f,hx,hy] at this
    exact this
  · intro z hz
    obtain ⟨_|⟨x,hx⟩,rfl⟩ := e.surjective z
    · exact (hz rfl).elim
    · exact ⟨x,hx,by simp [f,hx]⟩

namespace Side
variable (a : Side S l)

lemma ne {x} (hx : x ∈ S) : a.q x ≠ a.p := fun h => (a.out x).mp h hx

def graph (G : SimpleGraph (Fin n)) : SimpleGraph (Fin l) where
  Adj z w := z ≠ w ∧ ∃ x y, (x ∈ S ∨ y ∈ S) ∧ (G.Adj x y ∧ a.q x = z ∧ a.q y = w)
  symm := by
    constructor
    rintro z w ⟨h,x,y,hx,e,rfl,rfl⟩
    exact ⟨h.symm,y,x,hx.symm,e.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma push {x y} (hx : x ∈ S) (e : G.Adj x y) : (a.graph G).Adj (a.q x) (a.q y) :=
  ⟨fun h => e.ne (a.inj hx h), x, y, Or.inl hx, e, rfl, rfl⟩

lemma lift_adj {x z} (hx : x ∈ S) (e : (a.graph G).Adj (a.q x) z) :
    ∃ y, G.Adj x y ∧ a.q y = z := by
  obtain ⟨_,u,y,_,g,h,k⟩ := e
  obtain rfl := a.inj hx h.symm
  exact ⟨y,g,k⟩

lemma inside {x y} (hx : x ∈ S) (hy : y ∈ S) :
    (a.graph G).Adj (a.q x) (a.q y) ↔ G.Adj x y := by
  refine ⟨fun h => ?_, a.push hx⟩
  obtain ⟨z,e,hz⟩ := a.lift_adj hx h
  obtain rfl := a.inj hy hz.symm
  exact e

lemma marker (G : SimpleGraph (Fin n)) :
    (a.graph G).neighborSet a.p = a.q '' ports G S := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := a.cover z (show (a.graph G).Adj a.p z from h).ne.symm
    obtain ⟨y,e,hy⟩ := a.lift_adj hx (Adj.symm h)
    exact ⟨x,⟨hx,y,(a.out y).mp hy,e⟩,rfl⟩
  · rintro ⟨x,⟨hx,y,hy,e⟩,rfl⟩
    have h := a.push hx e
    rw [(a.out y).mpr hy] at h
    exact h.symm

lemma marker_card (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    ((a.graph G).neighborSet a.p).ncard = cut G S := by
  rw [a.marker, Set.InjOn.ncard_image, ports_card hu]
  exact fun _ hx _ _ eq => a.inj hx.1 eq

lemma local_inj {x} (hu : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    Set.InjOn a.q (G.neighborSet x) := by
  intro y hy z hz eq
  by_cases h : y ∈ S
  · exact a.inj h eq
  · exact (Set.ncard_le_one (Set.toFinite _)).mp hu y ⟨hy,h⟩ z ⟨hz,(a.out z).mp (eq.symm.trans ((a.out y).mpr h))⟩

lemma degree {d : ℕ} (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1)
    (reg : ∀ x, (G.neighborSet x).ncard = d) (hc : cut G S = d) :
    ∀ z, ((a.graph G).neighborSet z).ncard = d := by
  intro z
  by_cases h : z = a.p
  · subst z; exact (a.marker_card hu).trans hc
  obtain ⟨x,hx,rfl⟩ := a.cover z h
  have he : (a.graph G).neighborSet (a.q x) = a.q '' G.neighborSet x := by
    ext w
    exact ⟨fun e => a.lift_adj hx e, by rintro ⟨y,g,rfl⟩; exact a.push hx g⟩
  rw [he, Set.InjOn.ncard_image (a.local_inj (hu x hx)), reg]

lemma mono (sub : F ≤ G) : a.graph F ≤ a.graph G := by
  rintro z w ⟨h,x,y,hx,e,h1,h2⟩
  exact ⟨h,x,y,hx,sub e,h1,h2⟩
end Side

/-- Count the internal edges once from each color. The two numbers of
outgoing edges differ by a multiple of three and add up to three. -/
lemma same_color (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : cut G S = 3) {x y} (hx : x ∈ ports G S) (hy : y ∈ ports G S) :
    c x = c y := by
  by_contra h
  let f (z : Fin n) := (G.neighborSet z \ (S : Set (Fin n))).ncard
  let P := fun z => c z = c x
  let A := S.filter P
  let B := S.filter fun z => ¬ P z
  have bal (U V : Finset (Fin n))
      (sub : ∀ z ∈ U, ∀ w, G.Adj z w → (w ∈ S ↔ w ∈ V)) :
      U.sum f + between G U V = U.card * 3 := by
    unfold between
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ U, 3 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have eq : G.neighborSet z ∩ (V : Set (Fin n)) =
            G.neighborSet z ∩ (S : Set (Fin n)) := by
          ext w
          exact and_congr_right fun e => (sub z hz w e).symm
        rw [eq]
        exact (parts G S z).trans (reg z)
      _ = _ := by simp
  have ha := bal A B (by
    intro z hz w e
    have ez : c z = c x := (Finset.mem_filter.mp hz).2
    have ew : ¬ P w := fun hw => c.valid e (ez.trans (Eq.symm hw))
    simp [B,ew])
  have hb := bal B A (by
    intro z hz w e
    have ez : c z ≠ c x := (Finset.mem_filter.mp hz).2
    have ew : P w := by
      unfold P
      have := c.valid e
      omega
    simp [A,ew])
  rw [between_swap] at hb
  have tot : A.sum f + B.sum f = 3 :=
    (Finset.sum_filter_add_sum_filter_not S P f).trans hc
  have pos (U : Finset (Fin n)) (z) (hz : z ∈ ports G S) (hm : z ∈ U) :
      0 < U.sum f := by
    obtain ⟨_,w,hw,e⟩ := hz
    have hf : 0 < f z := by
      unfold f
      rw [Set.ncard_pos]
      exact ⟨w,e,hw⟩
    exact hf.trans_le (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hm)
  have := pos A x hx (Finset.mem_filter.mpr ⟨hx.1,rfl⟩)
  have := pos B y hy (Finset.mem_filter.mpr ⟨hy.1,Ne.symm h⟩)
  omega

lemma Side.bipartite (a : Side S l) (bip : G.IsBipartite)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (hc : cut G S = 3)
    (port : (ports G S).Nonempty) : (a.graph G).IsBipartite := by
  obtain ⟨c⟩ := bip
  obtain ⟨v,hv⟩ := port
  let col := fun z => if h : z = a.p then (1 - c v : Fin 2)
    else c (a.cover z h).choose
  have inside {x} (hx : x ∈ S) : col (a.q x) = c x := by
    simp only [col, dif_neg (a.ne hx)]
    exact congrArg c (a.inj hx (a.cover _ (a.ne hx)).choose_spec.2.symm).symm
  have good {x y} (hx : x ∈ S) (e : G.Adj x y) : col (a.q x) ≠ col (a.q y) := by
    rw [inside hx]
    by_cases hy : y ∈ S
    · rw [inside hy]; exact c.valid e
    rw [(a.out y).mpr hy, same_color c reg hc (x := x) ⟨hx,y,hy,e⟩ hv]
    simp only [col, dif_pos rfl]
    generalize c v = d
    fin_cases d <;> decide
  refine ⟨Coloring.mk col ?_⟩
  rintro z w ⟨_,x,y,h,e,rfl,rfl⟩
  exact h.elim (fun hx => good hx e) (fun hy => (good hy e.symm).symm)

end CapCut

namespace CapCut
-- Parity proof adapted from @bigdegenenergy as credited above.
open Classical in
noncomputable def matchingEquiv {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w) :
    {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} where
  toFun x :=
    let w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    have hwt : w ∈ t := by
      rcases hbip.mem_of_adj (hPG hw) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
    ⟨w, hwt⟩
  invFun y :=
    let v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    have hvs : v ∈ s := by
      rcases hbip.mem_of_adj (hPG hv) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Set.disjoint_right.mp hbip.disjoint y.2)
      · exact h
    ⟨v, hvs⟩
  left_inv x := by
    apply Subtype.ext
    set w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    exact ((Classical.choose_spec (hP w)).2 x.1 hw.symm).symm
  right_inv y := by
    apply Subtype.ext
    set v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    exact ((Classical.choose_spec (hP v)).2 y.1 hv.symm).symm

lemma matchingEquiv_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) :
    P.Adj x.1 (matchingEquiv hbip hPG hP x).1 :=
  (Classical.choose_spec (hP x.1)).1

lemma matchingEquiv_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) (y : {y : Fin n // y ∈ t}) :
    matchingEquiv hbip hPG hP x = y ↔ P.Adj x.1 y.1 := by
  constructor
  · rintro rfl
    exact matchingEquiv_adj hbip hPG hP x
  · intro hxy
    apply Subtype.ext
    have hadj := matchingEquiv_adj hbip hPG hP x
    exact (hP x.1).unique hadj hxy

open Classical in
lemma perm_sign_neg_one_of_connected {n : ℕ}
    {G P₁ P₂ : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t)
    (hP₁G : P₁ ≤ G) (hP₂G : P₂ ≤ G)
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v))
    (hconn : (P₁ ⊔ P₂).Connected)
    (heven : Even (Fintype.card {x : Fin n // x ∈ s})) :
    let f₁ := matchingEquiv hbip hP₁G hP₁
    let f₂ := matchingEquiv hbip hP₂G hP₂
    let τ : Equiv.Perm {x : Fin n // x ∈ s} := f₁.trans f₂.symm
    Equiv.Perm.sign τ = -1 := by
  intro f₁ f₂ τ
  have hno_fix : ∀ x : {x : Fin n // x ∈ s}, τ x ≠ x := by
    intro x hfix
    have hfx : f₁ x = f₂ x := by
      have := congrArg f₂ hfix
      simpa [τ] using this
    have hadj₁ : P₁.Adj x.1 (f₁ x).1 := matchingEquiv_adj hbip hP₁G hP₁ x
    have hadj₂ : P₂.Adj x.1 (f₂ x).1 := matchingEquiv_adj hbip hP₂G hP₂ x
    exact hdisj x.1 (f₁ x).1 ⟨hadj₁, hfx ▸ hadj₂⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_ne : Nonempty {x : Fin n // x ∈ s} := by
    obtain ⟨w, hw, _⟩ := hP₁ v₀
    rcases hbip.mem_of_adj (hP₁G hw) with ⟨hvs, _⟩ | ⟨_, hws⟩
    · exact ⟨⟨v₀, hvs⟩⟩
    · exact ⟨⟨w, hws⟩⟩
  obtain ⟨x₀⟩ := hs_ne
  set A : Set {x : Fin n // x ∈ s} := {x | τ.SameCycle x₀ x}
  set B : Set {y : Fin n // y ∈ t} := f₁ '' A
  set C : Set (Fin n) := (Subtype.val '' A) ∪ (Subtype.val '' B)
  have hx₀_C : x₀.1 ∈ C := Or.inl ⟨x₀, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  have hclosed : ∀ u v : Fin n, u ∈ C → (P₁ ⊔ P₂).Adj u v → v ∈ C := by
    intro u v hu hadj
    rcases hu with ⟨x, hxA, rfl⟩ | ⟨y, ⟨x, hxA, rfl⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₁ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₁G hP₁ x ⟨v, hvt⟩).mpr h1
        exact Or.inr ⟨⟨v, hvt⟩, ⟨x, hxA, hfx⟩, rfl⟩
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₂ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₂G hP₂ x ⟨v, hvt⟩).mpr h2
        have hinv_eq : f₁ (τ⁻¹ x) = ⟨v, hvt⟩ := by
          have : τ⁻¹ x = f₁.symm (f₂ x) := rfl
          rw [this, Equiv.apply_symm_apply, hfx]
        have hx'_A : τ⁻¹ x ∈ A := by
          have hsc : τ.SameCycle x (τ⁻¹ x) := ⟨-1, by simp⟩
          exact hxA.trans hsc
        exact Or.inr ⟨⟨v, hvt⟩, ⟨τ⁻¹ x, hx'_A, hinv_eq⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₁ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₁G hP₁ ⟨v, hvs⟩ (f₁ x)).mpr h1.symm
        have hvx : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = x := f₁.injective hfx
        exact Or.inl ⟨⟨v, hvs⟩, hvx ▸ hxA, rfl⟩
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₂ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₂G hP₂ ⟨v, hvs⟩ (f₁ x)).mpr h2.symm
        have hv_eq : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = τ x := by
          have := congrArg f₂.symm hfx
          simpa [τ] using this
        have hτx_A : τ x ∈ A := by
          have hsc : τ.SameCycle x (τ x) := ⟨1, by simp⟩
          exact hxA.trans hsc
        exact Or.inl ⟨⟨v, hvs⟩, hv_eq ▸ hτx_A, rfl⟩
  have hall_C : ∀ u : Fin n, u ∈ C := by
    intro u
    obtain ⟨w⟩ := hconn x₀.1 u
    have hwalk : ∀ {a b : Fin n} (p : (P₁ ⊔ P₂).Walk a b), a ∈ C → b ∈ C := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)
    exact hwalk w hx₀_C
  have hsame : ∀ y : {x : Fin n // x ∈ s}, τ.SameCycle x₀ y := by
    intro y
    rcases hall_C y.1 with ⟨x, hxA, hxy⟩ | ⟨z, _, hzy⟩
    · have : y = x := Subtype.ext hxy.symm
      exact this ▸ hxA
    · exact absurd (hzy ▸ z.2) (Set.disjoint_left.mp hbip.disjoint y.2)
  have hcyc : τ.IsCycle := by
    rw [Equiv.Perm.isCycle_iff_sameCycle (hno_fix x₀)]
    intro y
    exact ⟨fun _ => hno_fix y, fun _ => hsame y⟩
  have hsupp : τ.support = Finset.univ := by
    ext y
    simp [Equiv.Perm.mem_support, hno_fix y]
  rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, Finset.card_univ]
  obtain ⟨r, hr⟩ := heven
  rw [hr, ← two_mul, pow_mul]
  simp

lemma three {n k : ℕ} {G : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t) (hk3 : 3 ≤ k)
    (hreg : ∀ v, (G.neighborSet v).ncard = k) :
    ∃ P₁ P₂ P₃ : SimpleGraph (Fin n), P₁ ≤ G ∧ P₂ ≤ G ∧ P₃ ≤ G ∧
      (∀ v, ∃! w, P₁.Adj v w) ∧ (∀ v, ∃! w, P₂.Adj v w) ∧ (∀ v, ∃! w, P₃.Adj v w) ∧
      (∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v)) ∧ (∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v)) ∧
      (∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨M₁, hM₁⟩ := exists_perfectMatching_of_regular_bipartite hbip hk1 hreg
  have hdel₁ := delete_matching_regular M₁ hM₁ hreg
  set G₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ M₁.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hG₁G : G₁ ≤ G := hdel₁.1
  have hG₁reg : ∀ v, (G₁.neighborSet v).ncard = k - 1 := hdel₁.2.1
  have hdisj₁ : ∀ u v, ¬ (M₁.Adj u v ∧ G₁.Adj u v) := hdel₁.2.2
  have hG₁bip : G₁.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (hG₁G hadj)⟩
  obtain ⟨M₂, hM₂⟩ := exists_perfectMatching_of_regular_bipartite hG₁bip (by omega) hG₁reg
  have hdel₂ := delete_matching_regular M₂ hM₂ hG₁reg
  set G₂ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G₁.Adj u v ∧ ¬ M₂.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G₁.loopless.irrefl _ h.1⟩ }
  have hG₂G₁ : G₂ ≤ G₁ := hdel₂.1
  have hG₂reg : ∀ v, (G₂.neighborSet v).ncard = k - 2 := hdel₂.2.1
  have hdisj₂ : ∀ u v, ¬ (M₂.Adj u v ∧ G₂.Adj u v) := hdel₂.2.2
  have hG₂bip : G₂.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hG₁bip.mem_of_adj (hG₂G₁ hadj)⟩
  obtain ⟨M₃, hM₃⟩ := exists_perfectMatching_of_regular_bipartite hG₂bip (by omega) hG₂reg
  let P₁ := M₁.spanningCoe
  let P₂ := M₂.spanningCoe
  let P₃ := M₃.spanningCoe
  have hP₁G : P₁ ≤ G := fun _ _ h => M₁.adj_sub h
  have hP₂G : P₂ ≤ G := fun _ _ h => hG₁G (M₂.adj_sub h)
  have hP₃G : P₃ ≤ G := fun _ _ h => hG₁G (hG₂G₁ (M₃.adj_sub h))
  have hP₁ : ∀ v, ∃! w, P₁.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₁
  have hP₂ : ∀ v, ∃! w, P₂.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₂
  have hP₃ : ∀ v, ∃! w, P₃.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₃
  have hd₁₂ : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v) :=
    fun u v ⟨h1, h2⟩ => hdisj₁ u v ⟨h1, M₂.adj_sub h2⟩
  have hd₂₃ : ∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h2, h3⟩ => hdisj₂ u v ⟨h2, M₃.adj_sub h3⟩
  have hd₁₃ : ∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h1, h3⟩ => hdisj₁ u v ⟨h1, hG₂G₁ (M₃.adj_sub h3)⟩
  exact ⟨P₁,P₂,P₃,hP₁G,hP₂G,hP₃G,hP₁,hP₂,hP₃,hd₁₂,hd₂₃,hd₁₃⟩

/-- At most one of three disjoint perfect matchings uses the specified
edge. The union of the other two is the desired factor. -/
lemma avoid {n : ℕ} {G : SimpleGraph (Fin n)} (bip : G.IsBipartite)
    (hreg : ∀ v, (G.neighborSet v).ncard = 3) (x y : Fin n) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Adj x y := by
  classical
  obtain ⟨s,t,hbip⟩ := bip.exists_isBipartiteWith
  obtain ⟨P,Q,R,hP,hQ,hR,p,q,r,pq,qr,pr⟩ := three hbip (le_refl 3) hreg
  have pair {A B : SimpleGraph (Fin n)} (m : ∀ v, ∃! w, A.Adj v w)
      (k : ∀ v, ∃! w, B.Adj v w) (d : ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v)) :
      ∀ v, ((A ⊔ B).neighborSet v).ncard = 2 := by
    intro v
    rw [OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact sup_matchings_isRegularOfDegree_two m k d v
  by_cases a : P.Adj x y
  · exact ⟨Q ⊔ R,sup_le hQ hR,pair q r qr,fun e =>
      Or.elim e (fun b => pq x y ⟨a,b⟩) (fun b => pr x y ⟨a,b⟩)⟩
  by_cases b : Q.Adj x y
  · exact ⟨P ⊔ R,sup_le hP hR,pair p r pr,fun e =>
      Or.elim e a (fun c => qr x y ⟨b,c⟩)⟩
  exact ⟨P ⊔ Q,sup_le hP hQ,pair p q pq,fun e => Or.elim e a b⟩

lemma parity : OMA.R_arxiv_2504_12095_R1.H1 := by
  classical
  intro n k G hmod hk3 hbip_ex hreg hTFH
  obtain ⟨s, t, hbip⟩ := hbip_ex.exists_isBipartiteWith
  have hk1 : 1 ≤ k := by omega
  have hcard_st := hbip.card_eq_of_regular hk1 hreg
  have heven_s : Even (Fintype.card {x : Fin n // x ∈ s}) := by
    have hcard_eq : Fintype.card {x : Fin n // x ∈ s} = s.toFinset.card := by
      simp
    rw [hcard_eq]
    have h2 : n = 2 * s.toFinset.card := hcard_st.2
    have hne_mod : s.toFinset.card % 2 = 0 := by omega
    exact Nat.even_iff.mpr hne_mod
  obtain ⟨P₁,P₂,P₃,hP₁G,hP₂G,hP₃G,hP₁,hP₂,hP₃,hd₁₂,hd₂₃,hd₁₃⟩ := three hbip hk3 hreg
  have hconn₁₂ : (P₁ ⊔ P₂).Connected :=
    hTFH.2 (P₁ ⊔ P₂) (sup_le hP₁G hP₂G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₂ hd₁₂)
  have hconn₂₃ : (P₂ ⊔ P₃).Connected :=
    hTFH.2 (P₂ ⊔ P₃) (sup_le hP₂G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₂ hP₃ hd₂₃)
  have hconn₁₃ : (P₁ ⊔ P₃).Connected :=
    hTFH.2 (P₁ ⊔ P₃) (sup_le hP₁G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₃ hd₁₃)
  have hs₁₂ := perm_sign_neg_one_of_connected hbip hP₁G hP₂G hP₁ hP₂ hd₁₂ hconn₁₂ heven_s
  have hs₂₃ := perm_sign_neg_one_of_connected hbip hP₂G hP₃G hP₂ hP₃ hd₂₃ hconn₂₃ heven_s
  have hs₁₃ := perm_sign_neg_one_of_connected hbip hP₁G hP₃G hP₁ hP₃ hd₁₃ hconn₁₃ heven_s
  dsimp only at hs₁₂ hs₂₃ hs₁₃
  set f₁ := matchingEquiv hbip hP₁G hP₁
  set f₂ := matchingEquiv hbip hP₂G hP₂
  set f₃ := matchingEquiv hbip hP₃G hP₃
  have hmul_perm : (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
      (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) =
      (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) := by
    ext x
    simp [Equiv.Perm.mul_apply]
  have hcontr : (-1 : ℤˣ) = 1 := by
    calc
      (-1 : ℤˣ) = Equiv.Perm.sign (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        hs₁₃.symm
      _ = Equiv.Perm.sign ((f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s})) := by rw [hmul_perm]
      _ = Equiv.Perm.sign (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            Equiv.Perm.sign (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        Equiv.Perm.sign_mul _ _
      _ = (-1) * (-1) := by rw [hs₂₃, hs₁₂]
      _ = 1 := by norm_num
  exact absurd hcontr (by decide)

end CapCut

namespace CapCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
open OMA.R_arxiv_2504_12095_R1 (ncard_neighborSet_eq_degree)
variable {n l r : ℕ} {S T : Finset (Fin n)} {G F : SimpleGraph (Fin n)}

lemma reg_two {F : SimpleGraph (Fin n)} (d : ∀ x, (F.neighborSet x).ncard = 2) :
    F.IsRegularOfDegree 2 := by
  intro x
  rw [← ncard_neighborSet_eq_degree]
  exact d x

lemma two_reg {F : SimpleGraph (Fin n)} (d : F.IsRegularOfDegree 2) :
    ∀ x, (F.neighborSet x).ncard = 2 := by
  intro x
  rw [ncard_neighborSet_eq_degree]
  exact d x

def uniquePort (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1

lemma port_mono (hu : uniquePort G S) (sub : F ≤ G) : uniquePort F S :=
  fun x hx => (Set.ncard_le_ncard
    (show (F.neighborSet x \ (S : Set (Fin n))) ⊆ (G.neighborSet x \ (S : Set (Fin n)))
      from fun _ h => ⟨sub h.1,h.2⟩)).trans (hu x hx)

def crossTwo (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → (∀ x, (F.neighborSet x).ncard = 2) → cut F S = 2

namespace Side
variable (a : Side S l)

/-- The factor on the contracted graph omits one edge at the marker.
Avoid its original cut edge. The two-crossing hypothesis then forces
the original factor to use both of the remaining cut edges. -/
lemma prescribed (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hu : uniquePort G S) (hc : cut G S = 3) (ht : crossTwo G S)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G) (d : ∀ z, (H.neighborSet z).ncard = 2) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧
      (a.graph F).neighborSet a.p = H.neighborSet a.p := by
  have large := (a.marker_card hu).trans hc
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ (a.graph G).neighborSet a.p, w ∉ H.neighborSet a.p := by
    by_contra! h
    have := Set.ncard_le_ncard (show (a.graph G).neighborSet a.p ⊆ H.neighborSet a.p from h)
    rw [large,d] at this
    omega
  rw [a.marker] at hw
  obtain ⟨x,⟨hx,y,hy,e⟩,rfl⟩ := hw
  obtain ⟨F,hF,dF,he⟩ := avoid bip reg x y
  have miss : a.q x ∉ (a.graph F).neighborSet a.p := by
    rw [a.marker]
    rintro ⟨z,⟨_,v,hv,f⟩,eq⟩
    obtain rfl := a.inj hx eq.symm
    have ev := (Set.ncard_le_one (Set.toFinite _)).mp (hu x hx) v ⟨hF f,hv⟩ y ⟨e,hy⟩
    exact he (ev ▸ f)
  have size : ((a.graph G).neighborSet a.p \ {a.q x}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem,large]
    rw [a.marker]; exact ⟨x,⟨hx,y,hy,e⟩,rfl⟩
  have eq {B : SimpleGraph (Fin l)} (hB : B ≤ a.graph G)
      (no : a.q x ∉ B.neighborSet a.p) (two : (B.neighborSet a.p).ncard = 2) :
      B.neighborSet a.p = (a.graph G).neighborSet a.p \ {a.q x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro z hz
      exact ⟨hB hz,fun (eq : z = a.q x) => no (eq ▸ hz)⟩
    · rw [two,size]
  exact ⟨F,hF,dF,(eq (a.mono hF) miss ((a.marker_card (port_mono hu hF)).trans
    (ht F hF dF))).trans (eq sub hn (d a.p)).symm⟩

/-- Project walks through the contraction, skipping collapsed edges. -/
lemma project {H : SimpleGraph (Fin l)} (conn : F.Connected)
    (proj : ∀ x y, F.Adj x y → a.q x = a.q y ∨ H.Adj (a.q x) (a.q y))
    (out : ∃ b, b ∉ S) : H.Connected := by
  obtain ⟨b,hb⟩ := out
  have go : ∀ {i j}, F.Walk i j → H.Reachable (a.q i) (a.q j) := by
    intro i j w
    induction w with
    | nil => exact Reachable.refl _
    | cons e _ ih =>
      rcases proj _ _ e with eq | he
      · rw [eq]; exact ih
      · exact he.reachable.trans ih
  refine (connected_iff_exists_forall_reachable H).mpr ⟨a.p,fun z => ?_⟩
  by_cases hz : z = a.p
  · rw [hz]
  obtain ⟨x,_,rfl⟩ := a.cover z hz
  rw [← (a.out b).mpr hb]
  exact go (conn b x).some
end Side

namespace Side
variable (a : Side S l)

/-- Keep the entire outside, including the cut edges, of F. -/
def splice (F : SimpleGraph (Fin n)) (H : SimpleGraph (Fin l)) : SimpleGraph (Fin n) where
  Adj x y := if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y
  symm := by
    constructor
    intro x y h
    split at h
    · next a1 => rw [if_pos a1.symm]; exact h.symm
    · next a1 => rw [if_neg (fun e => a1 e.symm)]; exact h.symm
  loopless := by
    constructor
    intro x
    split <;> exact fun e => e.ne rfl

lemma splice_inside (hu : uniquePort G S) (hF : F ≤ G)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G)
    (matchPort : (a.graph F).neighborSet a.p = H.neighborSet a.p)
    {x y} (hx : x ∈ S) :
    (a.splice F H).Adj x y ↔ G.Adj x y ∧ H.Adj (a.q x) (a.q y) := by
  change (if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y) ↔ _
  by_cases hy : y ∈ S
  · rw [if_pos ⟨hx,hy⟩]
    exact ⟨fun h => ⟨(a.inside hx hy).mp (sub h),h⟩, And.right⟩
  rw [if_neg (fun h => hy h.2), (a.out y).mpr hy]
  have eq : H.Adj (a.q x) a.p ↔ (a.graph F).Adj (a.q x) a.p := by
    rw [adj_comm, adj_comm (a.graph F)]
    exact Set.ext_iff.mp matchPort.symm _
  rw [eq]
  constructor
  · intro e
    have g := a.push hx e
    rw [(a.out y).mpr hy] at g
    exact ⟨hF e,g⟩
  · rintro ⟨g,e⟩
    obtain ⟨z,f,hz⟩ := a.lift_adj hx e
    have zz := a.local_inj (hu x hx) (show z ∈ G.neighborSet x from hF f) g
      (hz.trans ((a.out y).mpr hy).symm)
    exact zz ▸ f

lemma splice_out {H : SimpleGraph (Fin l)} {x y} (hx : x ∉ S) :
    (a.splice F H).Adj x y ↔ F.Adj x y := by
  change (if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y) ↔ _
  rw [if_neg (fun h => hx h.1)]

lemma connected (tf : TwoFactorHamiltonian G) (outside : ∃ b, b ∉ S)
    (hu : uniquePort G S) (hF : F ≤ G) (dF : ∀ x, (F.neighborSet x).ncard = 2)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G) (d : ∀ z, (H.neighborSet z).ncard = 2)
    (matchPort : (a.graph F).neighborSet a.p = H.neighborSet a.p) : H.Connected := by
  have le : a.splice F H ≤ G := by
    intro x y e
    by_cases hx : x ∈ S
    · exact ((a.splice_inside hu hF sub matchPort hx).mp e).1
    exact hF ((a.splice_out hx).mp e)
  have deg : ∀ x, ((a.splice F H).neighborSet x).ncard = 2 := by
    intro x
    by_cases hx : x ∈ S
    · have eq : a.q '' (a.splice F H).neighborSet x = H.neighborSet (a.q x) := by
        ext z
        constructor
        · rintro ⟨y,e,rfl⟩
          exact ((a.splice_inside hu hF sub matchPort hx).mp e).2
        · intro e
          obtain ⟨y,g,rfl⟩ := a.lift_adj hx (sub e)
          exact ⟨y,(a.splice_inside hu hF sub matchPort hx).mpr ⟨g,e⟩,rfl⟩
      have inj : Set.InjOn a.q ((a.splice F H).neighborSet x) :=
        (a.local_inj (hu x hx)).mono (fun _ e => le e)
      rw [← inj.ncard_image, eq, d]
    · have eq : (a.splice F H).neighborSet x = F.neighborSet x :=
        Set.ext fun _ => a.splice_out hx
      rw [eq,dF]
  refine a.project (tf.2 _ le (by convert reg_two deg)) ?_ outside
  intro x y e
  by_cases hx : x ∈ S
  · exact Or.inr ((a.splice_inside hu hF sub matchPort hx).mp e).2
  by_cases hy : y ∈ S
  · exact Or.inr ((a.splice_inside hu hF sub matchPort hy).mp e.symm).2.symm
  exact Or.inl (((a.out x).mpr hx).trans ((a.out y).mpr hy).symm)
end Side

/-- A factor exists by contracting an original factor. To check every
factor, splice it into the original graph and project connectivity back.
The parity argument then gives the order of the contracted graph modulo four. -/
lemma Side.smaller (a : Side S l) (outside : ∃ b, b ∉ S)
    (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (hu : uniquePort G S)
    (hc : cut G S = 3) (ht : crossTwo G S) :
    l % 4 = 2 ∧ (a.graph G).IsBipartite ∧
      (∀ z, ((a.graph G).neighborSet z).ncard = 3) ∧ TwoFactorHamiltonian (a.graph G) := by
  have port : (ports G S).Nonempty := by
    rw [← Set.ncard_pos, ports_card hu, hc]
    decide
  have b := a.bipartite bip reg hc port
  have d := a.degree hu reg hc
  have ham : TwoFactorHamiltonian (a.graph G) := by
    constructor
    · obtain ⟨F,hF,h2⟩ := tf.1
      have dF := two_reg (F := F) (by convert h2)
      have hd := a.degree (port_mono hu hF) dF (ht F hF dF)
      exact ⟨a.graph F,a.mono hF,by convert reg_two hd⟩
    · intro H sub hd
      have dH := two_reg (F := H) (by convert hd)
      obtain ⟨F,hF,dF,eq⟩ := a.prescribed bip reg hu hc ht sub dH
      exact a.connected tf outside hu hF dF sub dH eq
  exact ⟨Classical.byContradiction (fun bad => parity l 3 _ bad (le_refl 3) b d ham),b,d,ham⟩

namespace Side
variable (a : Side S l) (b : Side Sᶜ r)

noncomputable def back (z : {u // u ≠ a.p}) : Fin n :=
  (a.cover z.val z.property).choose

lemma mem (z : {u // u ≠ a.p}) : a.back z ∈ S :=
  (a.cover z.val z.property).choose_spec.1

lemma retr (z : {u // u ≠ a.p}) : a.q (a.back z) = z.val :=
  (a.cover z.val z.property).choose_spec.2

lemma back_inj : Function.Injective a.back := by
  intro u v eq
  exact Subtype.ext ((a.retr u).symm.trans ((congrArg a.q eq).trans (a.retr v)))

lemma back_adj {u v : {z // z ≠ a.p}} :
    (a.graph G).Adj u.val v.val ↔ G.Adj (a.back u) (a.back v) := by
  have h := a.inside (G := G) (a.mem u) (a.mem v)
  rw [a.retr, a.retr] at h
  exact h

lemma back_port {u : {z // z ≠ a.p}} :
    (a.graph G).Adj a.p u.val ↔ ∃ y, y ∉ S ∧ G.Adj (a.back u) y := by
  change u.val ∈ (a.graph G).neighborSet a.p ↔ _
  rw [a.marker]
  constructor
  · rintro ⟨x,⟨_,h⟩,eq⟩
    rwa [a.inj (a.mem u) ((a.retr u).trans eq.symm)]
  · intro h
    exact ⟨_,⟨a.mem u,h⟩,a.retr u⟩

lemma onto {x} (hx : x ∈ S) : ∃ u, a.back u = x := by
  let u := (⟨a.q x,a.ne hx⟩ : {z // z ≠ a.p})
  exact ⟨u,a.inj (a.mem u) (a.retr u)⟩

lemma vertices : Function.Bijective (Sum.elim a.back b.back) := by
  constructor
  · rintro (u|u) (v|v) eq
    · exact congrArg Sum.inl (a.back_inj eq)
    · change a.back u = b.back v at eq
      exact (Finset.mem_compl.mp (b.mem v) (eq ▸ a.mem u)).elim
    · change b.back u = a.back v at eq
      exact (Finset.mem_compl.mp (b.mem u) (eq.symm ▸ a.mem v)).elim
    · exact congrArg Sum.inr (b.back_inj eq)
  · intro x
    by_cases h : x ∈ S
    · obtain ⟨u,he⟩ := a.onto h
      exact ⟨Sum.inl u,he⟩
    · obtain ⟨v,he⟩ := b.onto (Finset.mem_compl.mpr h)
      exact ⟨Sum.inr v,he⟩

def tip (u : (a.graph G).neighborSet a.p) : {z // z ≠ a.p} :=
  ⟨u.val,(show (a.graph G).Adj a.p u.val from u.property).ne.symm⟩

lemma partner (u : (a.graph G).neighborSet a.p) :
    ∃ v : (b.graph G).neighborSet b.p, G.Adj (a.back (a.tip u)) (b.back (b.tip v)) := by
  obtain ⟨y,hy,e⟩ := (a.back_port (G := G) (u := a.tip u)).mp u.property
  obtain ⟨v,rfl⟩ := b.onto (Finset.mem_compl.mpr hy)
  have he : (b.graph G).Adj b.p v.val :=
    (b.back_port (u := v)).mpr ⟨_,Finset.notMem_compl.mpr (a.mem _),e.symm⟩
  exact ⟨⟨v.val,he⟩,e⟩

/-- Each cut edge has a unique endpoint at each of the two sets of
ports. The two sets have equal size by counting the cut from both shores. -/
lemma pairing (hu : uniquePort G S) (hv : uniquePort G Sᶜ) :
    ∃ e : (a.graph G).neighborSet a.p ≃ (b.graph G).neighborSet b.p,
    ∀ (u : {z // z ≠ a.p}) (v : {z // z ≠ b.p}),
    G.Adj (a.back u) (b.back v) ↔
      ∃ h : (a.graph G).Adj a.p u.val, (e ⟨u.val,h⟩).val = v.val := by
  choose f hf using a.partner b (G := G)
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro u v eq
      have h := hf u
      rw [eq] at h
      have cap := hv _ (b.mem (b.tip (f v)))
      have eq' := (Set.ncard_le_one (Set.toFinite _)).mp cap
        _ ⟨h.symm,Finset.notMem_compl.mpr (a.mem (a.tip u))⟩
        _ ⟨(hf v).symm,Finset.notMem_compl.mpr (a.mem (a.tip v))⟩
      have e := congrArg Subtype.val (a.back_inj eq')
      exact Subtype.ext e
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change ((a.graph G).neighborSet a.p).ncard = ((b.graph G).neighborSet b.p).ncard
      rw [a.marker_card hu, b.marker_card hv, flip]
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro u v
  constructor
  · intro g
    have h := (a.back_port (G := G) (u := u)).mpr
      ⟨_,Finset.mem_compl.mp (b.mem v),g⟩
    let x : (a.graph G).neighborSet a.p := ⟨u.val,h⟩
    have eq := (Set.ncard_le_one (Set.toFinite _)).mp (hu _ (a.mem u))
      _ ⟨hf x,Finset.mem_compl.mp (b.mem (b.tip (f x)))⟩
      _ ⟨g,Finset.mem_compl.mp (b.mem v)⟩
    exact ⟨h,congrArg Subtype.val (b.back_inj eq)⟩
  · rintro ⟨h,eq⟩
    let x : (a.graph G).neighborSet a.p := ⟨u.val,h⟩
    have ev : b.tip (f x) = v := Subtype.ext eq
    rw [← ev]
    exact hf x

/-- Undo the two contractions. The cross edges are exactly the pairs
specified by the bijection of neighborhoods. -/
lemma glue (hu : uniquePort G S) (hv : uniquePort G Sᶜ) :
    ∃ e : (a.graph G).neighborSet a.p ≃ (b.graph G).neighborSet b.p,
      Nonempty (starProduct (a.graph G) (b.graph G) a.p b.p e ≃g G) := by
  obtain ⟨e,he⟩ := a.pairing b hu hv
  let D := starProduct (a.graph G) (b.graph G) a.p b.p e
  have ll (x y : {z // z ≠ a.p}) :
      D.Adj (.inl x) (.inl y) ↔ G.Adj (a.back x) (a.back y) := by
    rw [← a.back_adj]
    unfold D starProduct
    rw [fromRel_adj]
    change (_ ∧ ((a.graph G).Adj x.val y.val ∨ (a.graph G).Adj y.val x.val)) ↔ _
    exact ⟨fun h => h.2.elim id Adj.symm,fun h =>
      ⟨fun hh => h.ne (congrArg Subtype.val (Sum.inl.inj hh)),Or.inl h⟩⟩
  have rr (x y : {z // z ≠ b.p}) :
      D.Adj (.inr x) (.inr y) ↔ G.Adj (b.back x) (b.back y) := by
    rw [← b.back_adj]
    unfold D starProduct
    rw [fromRel_adj]
    change (_ ∧ ((b.graph G).Adj x.val y.val ∨ (b.graph G).Adj y.val x.val)) ↔ _
    exact ⟨fun h => h.2.elim id Adj.symm,fun h =>
      ⟨fun hh => h.ne (congrArg Subtype.val (Sum.inr.inj hh)),Or.inl h⟩⟩
  have lr (x : {z // z ≠ a.p}) (y : {z // z ≠ b.p}) :
      D.Adj (.inl x) (.inr y) ↔ G.Adj (a.back x) (b.back y) := by
    rw [he]
    simp [D,starProduct,fromRel_adj]
  refine ⟨e, ⟨⟨Equiv.ofBijective _ (a.vertices b), ?_⟩⟩⟩
  rintro (x|x) (y|y)
  · exact (ll x y).symm
  · exact (lr x y).symm
  · exact (G.adj_comm _ _).trans ((lr y x).symm.trans (D.adj_comm _ _))
  · exact (rr x y).symm
end Side
end CapCut

open CapCut

/-- Split at the supplied cut and identify the original graph with the
star product of the two smaller graphs. -/
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R1.H2 := by
  classical
  intro n G _ bip reg tf S hs ht hc h2
  have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hsc : 2 ≤ Sᶜ.card := by omega
  have cs : cut G S = 3 := hc
  have ct : cut G Sᶜ = 3 := (flip G S).trans cs
  have hu : uniquePort G S := fun _ h => unique_out bip reg tf hs cs h
  have hv : uniquePort G Sᶜ := fun _ h => unique_out bip reg tf hsc ct h
  have ts : crossTwo G S := fun F sub h => h2 F sub (by convert reg_two h)
  have tt : crossTwo G Sᶜ := fun F sub h => (flip F S).trans (ts F sub h)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
  let a := side S
  let b := side Sᶜ
  obtain ⟨al,ab,ad,ah⟩ := a.smaller ⟨y,Finset.mem_compl.mp hy⟩ bip reg tf hu cs ts
  obtain ⟨bl,bb,bd,bh⟩ := b.smaller ⟨x,Finset.notMem_compl.mpr hx⟩ bip reg tf hv ct tt
  exact ⟨S.card + 1,Sᶜ.card + 1,a.graph G,b.graph G,by omega,by omega,
    al,bl,ab,bb,ad,bd,ah,bh,a.p,b.p,a.glue b hu hv⟩
