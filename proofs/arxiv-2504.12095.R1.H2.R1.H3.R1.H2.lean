import OMAReductions.R_arxiv_2504_12095_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/-!
# The six-cycle case of the cubic 2-factor Hamiltonian conjecture

We use the obstruction from the parent reduction. A blocked hexagon splits
the graph into the hexagon and two outer parts. Each pair of parts shares
three edges. On either outer part the six outgoing ends consist of three
spokes to the hexagon and three links to the opposite part. All six ends
are in the same color class, with coincident ends allowed.

Suppose every 2-factor is connected. Reserve two ends of a part at distinct
vertices. Expansion and Hall give a local matching. In the complement the
four unused ends are paired. Alternating colors on the two paths allows
us to exchange which ends are matched. The proof encodes paths by closed
sets of vertices, using a directed chain to isolate a pair of ends.

Joining the matchings through the hexagon forces each link to share its
endpoint with a spoke on both sides. Expansion then leaves one vertex in
the smaller color class of each part. Hence the graph has order fourteen,
contradicting the lower bound in this step. One blocked hexagon suffices.

For context see Conjecture 1.1 in https://arxiv.org/abs/2504.12095 and
the cubic brace formulation in https://arxiv.org/abs/2408.08128.
The imported matching lemmas build on the parity proof by @bigdegenenergy.
-/

/-! Terminal argument for a blocked hexagon. The interface below describes
local completions on one side of the hexagon, along with necessary conditions
on compatible pairs of sides. First prove the abstract implication. -/
namespace Hexagon
abbrev I := Fin 3

/-- Each side has three spoke ends and three link ends.
'hit j a' means link j and spoke a meet the same vertex on this side.
'flat j a' means some completion using j,a in the matching joins the other
two links together and the other two spokes together in its complement.
'mix j a p' means some completion has paths connecting the other two
links k to spokes p k. Extend that bijection by p j = a.
'pure j a' means a completion matching the two links other than j
has a complementary path from j to a. -/
structure Side where
  hit : I → I → Prop
  flat : I → I → Prop
  mix : I → I → Equiv.Perm I → Prop
  pure : I → I → Prop
  single : ∀ {j a b}, hit j a → hit j b → a = b
  available : ∀ {j a}, ¬ hit j a → flat j a ∨ ∃ p, mix j a p
  free : ∀ {j a}, flat j a → ¬ hit j a
  fixed : ∀ {j a p}, mix j a p → p j = a
  forced : ∀ {j a k b p}, mix j a p → k ≠ j → b ≠ a → hit k b → p k = b
  separate : ∀ {j a k b}, flat j a → k ≠ j → b ≠ a → ¬ hit k b
  distinct : ∀ {j a k l}, (∃ p, mix j a p) → k ≠ l → k ≠ j → l ≠ j →
    ¬ (hit k a ∧ hit l a)
  /-- Alternating the complementary paths gives a matching using both other links. -/
  changeMix : ∀ {j a p}, mix j a p → ∃ b, pure j b ∧ b ≠ a
  /-- Alternate with k and b in the same new color. The two original red
  ends j and a cannot be connected by an alternating path in its complement. -/
  changeFlat : ∀ {j a k b}, flat j a → k ≠ j → b ≠ a →
    flat k b ∨ ∃ p, mix k b p ∧ p j ≠ a

/-- Constraints from the three ways to match through the hexagon. -/
structure Fits (L R : Side) : Prop where
  diagonal : ∀ {j a}, ¬ L.hit j a → ¬ R.hit j a → ¬ L.flat j a ∧ ¬ R.flat j a
  crossing : ∀ {j a b k c p q}, a ≠ b → k ≠ j → c ≠ a → c ≠ b →
    L.mix j a p → R.mix j b q → p k = c → q k ≠ c
  opposite : ∀ {j a b}, L.pure j a → R.pure j b → a = b

variable {L R : Side}

theorem Fits.symm (h : Fits L R) : Fits R L where
  diagonal := fun r l => (h.diagonal l r).symm
  crossing := fun ab kj ca cb hx hy ex ey => h.crossing (Ne.symm ab) kj cb ca hy hx ey ex
  opposite := fun r l => (h.opposite l r).symm

lemma third (a b : I) : ∃ c : I, c ≠ a ∧ c ≠ b := by
  revert a b
  decide

lemma freeSpoke (L : Side) (j : I) : ∃ a : I, ∀ b, b ≠ a → ¬ L.hit j b := by
  by_cases h : ∃ a, L.hit j a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun _ ne hb => ne (L.single hb ha)⟩
  · exact ⟨0,fun b _ hb => h ⟨b,hb⟩⟩

lemma common (h : Fits L R) (j : I) :
    ∃ a, (∃ p, L.mix j a p) ∧ (∃ q, R.mix j a q) := by
  obtain ⟨x,hx⟩ := freeSpoke L j
  obtain ⟨y,hy⟩ := freeSpoke R j
  obtain ⟨a,ax,ay⟩ := third x y
  have u := hx a ax
  have v := hy a ay
  have g := h.diagonal u v
  exact ⟨a,(L.available u).resolve_left g.1,(R.available v).resolve_left g.2⟩

lemma labels (h : Fits L R) (j : I) :
    ∃ a, L.pure j a ∧ R.pure j a := by
  obtain ⟨_,⟨_,l⟩,⟨_,r⟩⟩ := common h j
  obtain ⟨a,u,_⟩ := L.changeMix l
  obtain ⟨b,v,_⟩ := R.changeMix r
  obtain rfl := h.opposite u v
  exact ⟨a,u,v⟩

lemma flat_or_hit (h : Fits L R) {j a} (r : R.pure j a)
    (miss : ¬ L.hit j a) : L.flat j a := by
  rcases L.available miss with g|⟨p,hp⟩
  · exact g
  obtain ⟨b,m,ne⟩ := L.changeMix hp
  exact (ne (h.opposite m r)).elim

lemma covered (h : Fits L R) {j a} (r : R.pure j a) :
    L.hit j a ∨ R.hit j a := by
  by_cases g : L.hit j a
  · exact Or.inl g
  exact Or.inr (by
    by_contra v
    exact (h.diagonal g v).1 (flat_or_hit h r g))

lemma inj_spoke (h : Fits L R) {j k a}
    (l : L.hit j a) (r : L.hit k a) : j = k := by
  by_contra ne
  obtain ⟨i,ij,ik⟩ := third j k
  obtain ⟨x,p,_⟩ := common h i
  by_cases ax : a = x
  · subst x
    exact L.distinct p ne ij.symm ik.symm ⟨l,r⟩
  obtain ⟨q,hq⟩ := p
  exact ne (q.injective ((L.forced hq ij.symm ax l).trans (L.forced hq ik.symm ax r).symm))

lemma fill (h : Fits L R) {t : I → I} (r : ∀ j, R.pure j (t j))
    {i j : I} (ij : i ≠ j) (hi : L.hit i (t i)) (hj : L.hit j (t j)) :
    ∀ k, L.hit k (t k) := by
  intro k
  by_contra miss
  have f := flat_or_hit h (r k) miss
  have ik : i ≠ k := by rintro rfl; contradiction
  have jk : j ≠ k := by rintro rfl; contradiction
  have eq₁ : t i = t k := by by_contra ne; exact L.separate f ik ne hi
  have eq₂ : t j = t k := by by_contra ne; exact L.separate f jk ne hj
  rw [eq₁] at hi
  rw [eq₂] at hj
  exact ij (inj_spoke h hi hj)

lemma one_full (h : Fits L R) {t : I → I} (l : ∀ j, L.pure j (t j))
    (r : ∀ j, R.pure j (t j)) :
    (∀ i, L.hit i (t i)) ∨ (∀ i, R.hit i (t i)) := by
  have c (j) := covered h (r j)
  rcases c 0 with a|a <;> rcases c 1 with b|b <;> rcases c 2 with d|d
  all_goals first
    | exact Or.inl (fill h r (by decide : (0:I) ≠ 1) a b)
    | exact Or.inl (fill h r (by decide : (0:I) ≠ 2) a d)
    | exact Or.inl (fill h r (by decide : (1:I) ≠ 2) b d)
    | exact Or.inr (fill h.symm l (by decide : (0:I) ≠ 1) a b)
    | exact Or.inr (fill h.symm l (by decide : (0:I) ≠ 2) a d)
    | exact Or.inr (fill h.symm l (by decide : (1:I) ≠ 2) b d)

lemma other_full (h : Fits L R) {t : I → I} (l : ∀ j, L.pure j (t j))
    (u : ∀ i, L.hit i (t i)) : ∀ i, R.hit i (t i) := by
  have inj : Function.Injective t := by
    intro i j e
    have d := u i
    rw [e] at d
    exact inj_spoke h d (u j)
  intro j
  by_contra miss
  have f := flat_or_hit h.symm (l j) miss
  obtain ⟨k,kj⟩ := exists_ne j
  obtain ⟨m,mj,mk⟩ := third j k
  have free {i z} (ne : i ≠ z) : ¬ L.hit i (t z) :=
    fun d => ne (inj_spoke h d (u z))
  obtain ⟨p,hp⟩ := (L.available (free kj)).resolve_left
    (fun g => L.separate g mk (inj.ne mj) (u m))
  have pk : p k = t j := L.fixed hp
  have pm : p m = t m := L.forced hp mk (inj.ne mj) (u m)
  have last (x y z a : I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (ax : a ≠ x) (ay : a ≠ y) : a = z := by revert x y z a; decide
  have pj := last (t j) (t m) (t k) (p j) (inj.ne mj.symm) (inj.ne kj.symm) (inj.ne mk)
    (pk ▸ p.injective.ne kj.symm) (pm ▸ p.injective.ne mj.symm)
  rcases R.changeFlat f kj (inj.ne mj) with g | ⟨q,hq,ne⟩
  · exact (h.diagonal (free mk.symm) (R.free g)).2 g
  have qj := last (t j) (t m) (t k) (q j) (inj.ne mj.symm) (inj.ne kj.symm) (inj.ne mk)
    ne (by rw [← R.fixed hq]; exact q.injective.ne kj.symm)
  exact h.crossing (inj.ne mj.symm) kj.symm (inj.ne kj) (inj.ne mk.symm) hp hq pj qj

theorem forced_coincidences (h : Fits L R) :
    ∃ t : I ≃ I, ∀ i, L.hit i (t i) ∧ R.hit i (t i) := by
  choose t l r using labels h
  have d : (∀ i, L.hit i (t i)) ∧ (∀ i, R.hit i (t i)) := by
    rcases one_full h l r with u|v
    · exact ⟨u,other_full h l u⟩
    · exact ⟨other_full h.symm r v,v⟩
  have inj : Function.Injective t := by
    intro i j e
    have hi := d.1 i
    rw [e] at hi
    exact inj_spoke h hi (d.1 j)
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj), fun i => ⟨d.1 i,d.2 i⟩⟩
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {X Y Z W : Finset (Fin n)} {i : Fin 2}

structure Block (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (X Y : Finset (Fin n)) : Prop where
  size : Y.card = X.card + 2
  small : (X ∪ Y).card + 2 ≤ n
  row : ∀ x ∈ X, c x = i
  col : ∀ y ∈ Y, c y ≠ i
  adj : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  covers : ∀ y ∈ Y, ∃ x ∈ X, G.Adj x y

def Enough (G : SimpleGraph (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
    4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard

lemma enough (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard) :
    Enough G := by
  have two (T : Finset (Fin n)) (size : T.card = 2) :
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard := by
    calc
      4 = ∑ _x ∈ T, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have sub : G.neighborSet x ∩ (T : Set (Fin n)) ⊆ (↑(T.erase x) : Set (Fin n)) :=
          fun _ h => Finset.mem_erase.mpr ⟨(show G.Adj _ _ from h.1).ne.symm,h.2⟩
        have d := Set.ncard_le_ncard sub
        rw [Set.ncard_coe_finset,Finset.card_erase_of_mem hx] at d
        have := parts G T x
        rw [reg] at this
        omega
  intro T a b
  by_cases h : T.card = 2
  · exact two T h
  by_cases k : T.card + 2 = n
  · rw [← flip_cut G T]
    exact two _ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  exact le_trans (by decide : 4 ≤ 5) (big T (by omega) (by omega))

noncomputable def exits (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  (Y ×ˢ Xᶜ).filter fun e => G.Adj e.1 e.2

lemma mem_exits {x y : Fin n} :
    (x,y) ∈ exits G X Y ↔ x ∈ Y ∧ y ∉ X ∧ G.Adj x y := by
  simp [exits,and_assoc]

lemma Block.six (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    (exits G X Y).card = 6 := by
  have h : (exits G X Y).card =
      ∑ x ∈ Y, (G.neighborSet x \ (X : Set (Fin n))).ncard := by
    unfold exits
    rw [Finset.card_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter,← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [and_comm]
  have e := partition_count reg X Y X (fun _ _ _ _ => Iff.rfl)
  rw [swap G Y X] at e
  have g : (∑ x ∈ X, (G.neighborSet x ∩ (Y : Set (Fin n))).ncard) = X.card * 3 := by
    calc
      _ = ∑ _x ∈ X, (3 : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.inter_eq_self_of_subset_left (show G.neighborSet x ⊆ (Y : Set (Fin n))
          from fun y hy => s.adj x hx y hy),reg]
      _ = _ := by simp
  rw [g,s.size] at e
  omega

/-- After reserving any two distinct boundary vertices there is a matching
of the smaller class onto exactly the remaining larger class. -/
lemma Block.matching (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : Enough G) {a b : Fin n} (ha : a ∈ Y) (hb : b ∈ Y) (ab : a ≠ b) :
    ∃ f : X ≃ (↥(Y \ {a,b} : Finset (Fin n))), ∀ x, G.Adj x.val (f x).val := by
  let D := Y \ {a,b}
  have sub : ({a,b} : Finset (Fin n)) ⊆ Y := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have eq : D.card = X.card := by
    unfold D
    rw [Finset.card_sdiff_of_subset sub,Finset.card_pair ab,s.size]
    omega
  let R (x : X) (y : D) := G.Adj x.val y.val
  have hall (U : Finset X) : U.card ≤ (Finset.univ.filter fun y : D => ∃ x ∈ U, R x y).card := by
    by_cases non : U.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp non]
    let A := U.image (fun x => x.val)
    let T := Finset.univ.filter fun y : D => ∃ x ∈ U, R x y
    let B := T.image (fun y => y.val) ∪ {a,b}
    have ax : A ⊆ X := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have bys : B ⊆ Y := by
      refine Finset.union_subset ?_ sub
      intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_sdiff.mp z.property).1
    have all (x) (hx : x ∈ A) (y) (e : G.Adj x y) : y ∈ B := by
      by_cases hy : y ∈ ({a,b} : Finset (Fin n))
      · exact Finset.mem_union_right _ hy
      have yd : y ∈ D := Finset.mem_sdiff.mpr ⟨s.adj x (ax hx) y e,hy⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨y,yd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,e⟩,rfl⟩)
    have g := gain c i reg big (fun x hx => s.row x (ax hx)) (fun y hy => s.col y (bys hy))
      all (non.image _) (le_trans (Nat.add_le_add_right
        (Finset.card_le_card (Finset.union_subset_union ax bys)) _) s.small)
    have ba : B.card ≤ T.card + 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_pair ab]
      exact Nat.add_le_add_right Finset.card_image_le _
    have ca : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    change U.card ≤ T.card
    omega
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,eq]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {X Y Z W : Finset (Fin n)} {i : Fin 2}

structure Ends (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) where
  spoke : I → Fin n
  link : I → Fin n
  face : I → Fin n
  far : I → Fin n
  sep : Function.Injective spoke
  unique : Function.Injective (fun j => (link j,far j))
  first : ∀ a, (spoke a,face a) ∈ exits G X Y
  second : ∀ j, (link j,far j) ∈ exits G X Y
  apart : ∀ a j, face a ≠ far j

lemma Ends.cover (s : Block G c i X Y) (e : Ends G X Y)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) {x y}
    (edge : (x,y) ∈ exits G X Y) :
    (∃ a, x = e.spoke a ∧ y = e.face a) ∨ ∃ j, x = e.link j ∧ y = e.far j := by
  let f : I ⊕ I → Fin n × Fin n := Sum.elim (fun a => (e.spoke a,e.face a))
    (fun j => (e.link j,e.far j))
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (e.sep (congrArg Prod.fst h))
    · exact (e.apart a b (congrArg Prod.snd h)).elim
    · exact (e.apart b a (congrArg Prod.snd h.symm)).elim
    · exact congrArg Sum.inr (e.unique h)
  have eq : Finset.univ.image f = exits G X Y := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      cases a with
      | inl a => exact e.first a
      | inr j => exact e.second j
    · rw [Finset.card_image_of_injective _ inj,s.six reg,Finset.card_univ]
      simp [I]
  rw [← eq] at edge
  obtain ⟨a,_,h⟩ := Finset.mem_image.mp edge
  cases a with
  | inl a => exact Or.inl ⟨a,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩
  | inr j => exact Or.inr ⟨j,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩

lemma Ends.singleton (s : Block G c i X Y) (e : Ends G X Y)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (full : ∀ j, ∃ a, e.link j = e.spoke a) : X.card = 1 := by
  let T := Finset.univ.image e.spoke
  have ct : T.card = 3 := by
    unfold T
    rw [Finset.card_image_of_injective _ e.sep,Finset.card_univ]
    simp [I]
  have sub : T ⊆ Y := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_exits.mp (e.first a)).1
  let D := Y \ T
  have count : D.card + 1 = X.card := by
    have := Finset.card_le_card sub
    unfold D
    rw [Finset.card_sdiff_of_subset sub]
    have := s.size
    omega
  by_contra no
  have ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,ji⟩ := exists_ne i
  have one (x) (hx : x ∈ D) : c x = j := by
    have := s.col x (Finset.mem_sdiff.mp hx).1
    omega
  have all (x) (hx : x ∈ D) (y) (adj : G.Adj x y) : y ∈ X := by
    by_contra h
    obtain ⟨hy,nt⟩ := Finset.mem_sdiff.mp hx
    have out := mem_exits.mpr (show x ∈ Y ∧ y ∉ X ∧ G.Adj x y from ⟨hy,h,adj⟩)
    apply nt
    rcases e.cover s reg out with ⟨a,hx',_⟩|⟨k,hx',_⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hx'.symm⟩
    · obtain ⟨a,ha⟩ := full k
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,(hx'.trans ha).symm⟩
  have inc : D ∪ X ⊆ X ∪ Y :=
    Finset.union_subset (fun _ hx => Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)
      Finset.subset_union_left
  have := gain c j reg big one (fun x hx => by rw [s.row x hx]; exact ji.symm)
    all ne (le_trans (Nat.add_le_add_right (Finset.card_le_card inc) _) s.small)
  omega

lemma order (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {j} (s : Block G c i X Y) (v : Block G c j Z W)
    (size : n = 2 * (X.card + Z.card) + 10)
    (e : Ends G X Y) (d : Ends G Z W) (L R : Side) (h : Fits L R)
    (left : ∀ k a, L.hit k a → e.link k = e.spoke a)
    (right : ∀ k a, R.hit k a → d.link k = d.spoke a) : n = 14 := by
  obtain ⟨t,ht⟩ := forced_coincidences h
  have := e.singleton s reg big (fun k => ⟨_,left k (t k) (ht k).1⟩)
  have := d.singleton v reg big (fun k => ⟨_,right k (t k) (ht k).2⟩)
  omega

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

noncomputable def nbr (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).toFinset

lemma inc {y} : y ∈ nbr G X ↔ ∃ x ∈ X, G.Adj x y := by
  simp [nbr]

lemma makeBlock (c : G.Coloring (Fin 2)) (i : Fin 2) (one : ∀ x ∈ X, c x = i)
    (bound : 2 * X.card + 4 ≤ n)
    (tight : (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2) :
    Block G c i X (nbr G X) := by
  have eq : (nbr G X).card = X.card + 2 := by
    unfold nbr
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,tight]
  refine ⟨eq,?_,one,?_,fun x hx y h => inc.mpr ⟨x,hx,h⟩,fun _ h => inc.mp h⟩
  · have := Finset.card_union_le X (nbr G X)
    omega
  · intro y hy
    obtain ⟨x,hx,h⟩ := inc.mp hy
    exact fun e => c.valid h ((one x hx).trans e.symm)

structure Split (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (X Y Z W S : Finset (Fin n)) : Prop where
  left : Block G c i X Y
  right : Block G c j Z W
  ne : i ≠ j
  apart : Disjoint (X ∪ Y) (Z ∪ W)
  outside : Disjoint ((X ∪ Y) ∪ (Z ∪ W)) S
  cover : (X ∪ Y) ∪ (Z ∪ W) ∪ S = Finset.univ
  away : ∀ x ∈ X ∪ Z, ∀ u ∈ S, ¬ G.Adj x u

lemma Split.symm (p : Split G c i j X Y Z W S) : Split G c j i Z W X Y S where
  left := p.right
  right := p.left
  ne := p.ne.symm
  apart := p.apart.symm
  outside := by rw [Finset.union_comm (Z ∪ W)]; exact p.outside
  cover := by rw [Finset.union_comm (Z ∪ W)]; exact p.cover
  away := by rw [Finset.union_comm Z X]; exact p.away

lemma separate (c : G.Coloring (Fin 2)) (eq : n = 2 * (X.card + Z.card) + 10)
    (size : S.card = 6) (nx : X.Nonempty) (nz : Z.Nonempty)
    (far : ∀ x ∈ X ∪ Z, ∀ u ∈ S, x ≠ u ∧ ¬ G.Adj x u)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z)
    (tx : (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2)
    (tz : (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2) :
    ∃ i j, Split G c i j X (nbr G X) Z (nbr G Z) S := by
  obtain ⟨a,ha⟩ := nx
  obtain ⟨b,hb⟩ := nz
  have ne := (anti a ha b hb).1
  have L := makeBlock c (c a) (fun x hx => by have := (anti x hx b hb).1; omega) (by omega) tx
  have R := makeBlock c (c b) (fun z hz => by have := (anti a ha z hz).1; omega) (by omega) tz
  have dj : Disjoint (X ∪ nbr G X) (Z ∪ nbr G Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hz
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hz with k|k
    · exact (anti x h x k).1 rfl
    · obtain ⟨z,hz,g⟩ := inc.mp k
      exact (anti x h z hz).2 g.symm
    · obtain ⟨y,hy,g⟩ := inc.mp h
      exact (anti y hy x k).2 g
    · have := L.col x h
      have := R.col x k
      omega
  have ext : Disjoint ((X ∪ nbr G X) ∪ (Z ∪ nbr G Z)) S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact (far x (Finset.mem_union_left _ hx) x h).1 rfl
    · obtain ⟨y,hy,g⟩ := inc.mp hx
      exact (far y (Finset.mem_union_left _ hy) x h).2 g
    · exact (far x (Finset.mem_union_right _ hx) x h).1 rfl
    · obtain ⟨y,hy,g⟩ := inc.mp hx
      exact (far y (Finset.mem_union_right _ hy) x h).2 g
  have card {U V i} (s : Block G c i U V) : (U ∪ V).card = 2 * U.card + 2 := by
    have d : Disjoint U V := Finset.disjoint_left.mpr fun x h k => s.col x k (s.row x h)
    rw [Finset.card_union_of_disjoint d,s.size]
    omega
  refine ⟨_,_,L,R,ne,dj,ext,?_,fun x hx y hy => (far x hx y hy).2⟩
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint ext,
    Finset.card_union_of_disjoint dj,card L,card R]
  omega

lemma Split.spoke (p : Split G c i j X Y Z W S) {a y}
    (ha : a ∈ S) (ca : c a = i) (e : G.Adj a y) (out : y ∉ S) : y ∈ Y := by
  have h : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at h
  rcases h with ((hx|hy)|(hz|hw))|h
  · exact (p.away y (Finset.mem_union_left _ hx) a ha e.symm).elim
  · exact hy
  · exact (p.away y (Finset.mem_union_right _ hz) a ha e.symm).elim
  · have := p.right.col y hw
    have := p.ne
    have := c.valid e
    omega
  · contradiction

lemma Split.link (p : Split G c i j X Y Z W S) {x y}
    (h : (x,y) ∈ exits G X Y) (out : y ∉ S) : (y,x) ∈ exits G Z W := by
  obtain ⟨hx,ny,g⟩ := mem_exits.mp h
  refine mem_exits.mpr ⟨?_,fun u => Finset.disjoint_left.mp p.apart (Finset.mem_union_right _ hx) (Finset.mem_union_left _ u),g.symm⟩
  have all : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at all
  have := p.ne
  have := c.valid g
  have := p.left.col x hx
  rcases all with ((h|h)|(h|h))|h
  · contradiction
  · have := p.left.col y h; omega
  · have := p.right.row y h; omega
  · exact h
  · contradiction

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

structure Ring (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S : Finset (Fin n)) (A B : I → Fin n) : Prop where
  ma : ∀ a, A a ∈ S
  mb : ∀ b, B b ∈ S
  ca : ∀ a, c (A a) = i
  cb : ∀ b, c (B b) = j
  ia : Function.Injective A
  ib : Function.Injective B
  all : ∀ x ∈ S, (∃ a, x = A a) ∨ ∃ b, x = B b
  adj : ∀ a b, a ≠ b → G.Adj (A a) (B b)

lemma ring (c : G.Coloring (Fin 2)) (ij : i ≠ j) (f : Fin 6 ↪ Fin n)
    (cyc : ∀ u, G.Adj (f u) (f (u+1))) (hs : S = Finset.univ.image f) :
    ∃ A B, Ring G c i j S A B := by
  let l := fun (x : Fin 6) (a : I) => x + (⟨a.val,lt_trans a.isLt (by decide : 3 < 6)⟩ : Fin 6) * 2
  let r := fun (x : Fin 6) (a : I) => l x a + 3
  have indices : ∀ x, Function.Injective (l x) ∧ Function.Injective (r x) ∧
      (∀ y : Fin 6, (∃ a, y = l x a) ∨ ∃ b, y = r x b) ∧
      ∀ a b, a ≠ b → l x a + 1 = r x b ∨ r x b + 1 = l x a := by
    unfold Function.Injective r l
    decide +kernel
  obtain ⟨x,hx⟩ : ∃ x, c (f x) = i := by
    by_cases h : c (f 0) = i
    · exact ⟨0,h⟩
    · have := c.valid (cyc 0)
      exact ⟨0+1,by omega⟩
  have col (u : Fin 6) : c (f (u+1+1)) = c (f u) := by
    have := c.valid (cyc u)
    have := c.valid (cyc (u+1))
    omega
  have ca (a : I) : c (f (l x a)) = i := by
    have hl : ∀ (u : Fin 6) (z : I), l u z = u ∨ l u z = u+1+1 ∨ l u z = u+1+1+1+1 := by
      unfold l
      decide
    rcases hl x a with h|h|h
    · rw [h,hx]
    · rw [h,col,hx]
    · rw [h,col,col,hx]
  have cb (b : I) : c (f (r x b)) = j := by
    have he : ∀ u : Fin 6, u + 3 = u+1+1+1 := by decide
    change c (f (l x b + 3)) = j
    rw [he,col]
    have := c.valid (cyc (l x b))
    have := ca b
    omega
  have mem (k) : f k ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  obtain ⟨ia,ib,cover,edges⟩ := indices x
  refine ⟨fun a => f (l x a),fun b => f (r x b),fun _ => mem _,fun _ => mem _,ca,cb,
    f.injective.comp ia,f.injective.comp ib,?_,?_⟩
  · intro y hy
    rw [hs] at hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    rcases cover u with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact Or.inl ⟨_,congrArg f ha⟩
    · exact Or.inr ⟨_,congrArg f hb⟩
  · intro a b ab
    rcases edges a b ab with e|e
    · rw [← e]; exact cyc _
    · rw [← e]; exact (cyc _).symm

lemma spokes (p : Split G c i j X Y Z W S) (A : I → Fin n)
    (mem : ∀ a, A a ∈ S) (col : ∀ a, c (A a) = i) (inj : Function.Injective A)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ u : I → Fin n, Function.Injective u ∧ ∀ a, (u a,A a) ∈ exits G X Y := by
  have ex (a) : ∃ y, G.Adj (A a) y ∧ y ∉ S := by
    have pos : (G.neighborSet (A a) \ (S : Set (Fin n))).Nonempty := by
      rw [← Set.ncard_pos,out _ (mem a)]
      decide
    exact pos
  choose u hu using ex
  refine ⟨u,?_,?_⟩
  · intro a b e
    have g := hu b
    rw [← e] at g
    apply inj
    exact indep (hu a).1.symm g.1.symm (fun h => (hu a).2 (h.mpr (mem a)))
      (fun h => g.2 (h.mpr (mem b)))
  · intro a
    refine mem_exits.mpr ⟨p.spoke (mem a) (col a) (hu a).1 (hu a).2,?_,(hu a).1.symm⟩
    exact fun h => Finset.disjoint_left.mp p.outside (Finset.mem_union_left _
      (Finset.mem_union_left _ h)) (mem a)

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

lemma extract (p : Split G c i j X Y Z W S) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {A B} (r : Ring G c i j S A B)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ (e : Ends G X Y) (d : Ends G Z W), e.face = A ∧ d.face = B ∧
      e.far = d.link ∧ d.far = e.link := by
  obtain ⟨u,iu,hu⟩ := spokes p A r.ma r.ca r.ia out indep
  obtain ⟨v,iv,hv⟩ := spokes p.symm B r.mb r.cb r.ib out indep
  let E := Finset.univ.image fun a => (u a,A a)
  have sub : E ⊆ exits G X Y := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact hu _
  have ce : E.card = 3 := by
    unfold E
    rw [Finset.card_image_of_injective _ (fun x y h => iu (congrArg Prod.fst h)),
      Finset.card_univ]
    simp [I]
  let T := exits G X Y \ E
  have ct : T.card = 3 := by
    unfold T
    rw [Finset.card_sdiff_of_subset sub,p.left.six reg,ce]
  let f : I ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ct]; simp [I])
  let a := fun k => (f k).val.1
  let b := fun k => (f k).val.2
  have edge (k) : (a k,b k) ∈ exits G X Y := (Finset.mem_sdiff.mp (f k).property).1
  have bo (k) : b k ∉ S := by
    intro h
    obtain ⟨m,_,g⟩ := mem_exits.mp (edge k)
    have hca := p.left.col _ m
    have ne := c.valid g
    have ni := p.ne
    rcases r.all _ h with ⟨z,hz⟩ | ⟨z,hz⟩
    · have gu := (mem_exits.mp (hu z)).2.2
      have ua : u z ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (hu z)).1)) hs
      have aa : a k ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ m)) hs
      rw [hz] at g
      have eq := indep gu.symm g.symm (fun d => ua (d.mp (r.ma z))) (fun d => aa (d.mp (r.ma z)))
      exact (Finset.mem_sdiff.mp (f k).property).2 (Finset.mem_image.mpr
        ⟨z,Finset.mem_univ _,Prod.ext eq hz.symm⟩)
    · have : c (b k) = j := hz ▸ r.cb z
      omega
  have edge' (k) := p.link (edge k) (bo k)
  have ao (k) : a k ∉ S := fun h => Finset.disjoint_left.mp p.outside
    (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (edge k)).1)) h
  have inj : Function.Injective (fun k => (a k,b k)) :=
    fun _ _ h => f.injective (Subtype.ext h)
  have rev : Function.Injective (fun k => (b k,a k)) :=
    fun _ _ h => inj (congrArg Prod.swap h)
  exact ⟨⟨u,a,A,b,iu,inj,hu,edge,fun z k h => bo k (h ▸ r.ma z)⟩,
    ⟨v,b,B,a,iv,rev,hv,edge',fun z k h => ao k (h ▸ r.mb z)⟩,rfl,rfl,rfl,rfl⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut

/-- The graph-to-boundary implication proved in realisation below. -/
def Realisation : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)} {i j : Fin 2}
    {X Y Z W S : Finset (Fin n)} (e : Ends G X Y) (d : Ends G Z W),
    (∀ v, (G.neighborSet v).ncard = 3) → Enough G →
    (∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected) →
    Split G c i j X Y Z W S → Ring G c i j S e.face d.face →
    e.far = d.link → d.far = e.link →
    ∃ L R : Side, Fits L R ∧
      (∀ k a, L.hit k a ↔ e.link k = e.spoke a) ∧
      (∀ k a, R.hit k a ↔ d.link k = d.spoke a)

theorem conditional (realise : Realisation) :
    OMA.R_arxiv_2504_12095_R1_H2_R1_H3_R1.H2 := by
  intro n G large _ _ reg sq cuts hex c obstruction
  by_contra no
  have conn (F : SimpleGraph (Fin n)) (sub : F ≤ G)
      (deg : ∀ v, (F.neighborSet v).ncard = 2) : F.Connected :=
    Classical.byContradiction fun dis => no ⟨F,sub,deg,dis⟩
  have big := enough reg cuts
  obtain ⟨f,cyc⟩ := hex
  obtain ⟨X,Z,eq,x,z,far,anti,tx,tz⟩ := obstruction f cyc
  let S := Finset.univ.image f
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨i,j,p⟩ := separate c eq size (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (fun v hv w hw => by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
      exact far v hv k) anti tx tz
  obtain ⟨A,B,r⟩ := ring c p.ne f cyc (S := S) rfl
  obtain ⟨out,ind⟩ := hex_cut c reg sq f cyc (S := S) rfl
  obtain ⟨e,d,rfl,rfl,ed,de⟩ := extract p reg r out ind
  obtain ⟨L,R,h,l,r'⟩ := realise e d reg big conn p r ed de
  have := order reg big p.left p.right eq e d L R h
    (fun k a => (l k a).mp) (fun k a => (r' k a).mp)
  omega

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
abbrev Port := I ⊕ I
abbrev K : I → Port := Sum.inl
abbrev A : I → Port := Sum.inr
abbrev MapV (n : ℕ) := Fin n → Fin n
def Ends.src (e : Ends G X Y) : Port → Fin n := Sum.elim e.link e.spoke
def Ends.dst (e : Ends G X Y) : Port → Fin n := Sum.elim e.far e.face
variable {e : Ends G X Y}
lemma Ends.port (e : Ends G X Y) (t) : (e.src t,e.dst t) ∈ exits G X Y := by
  cases t with
  | inl k => exact e.second k
  | inr a => exact e.first a

lemma Ends.inj {p q} (h : e.src p = e.src q) (g : e.dst p = e.dst q) : p = q := by
  cases p <;> cases q
  · exact congrArg K (e.unique (Prod.ext h g))
  · exact (e.apart _ _ g.symm).elim
  · exact (e.apart _ _ g).elim
  · exact congrArg A (e.sep h)

structure Tile (c : G.Coloring (Fin 2)) (i : Fin 2) (e : Ends G X Y) : Prop where
  s : Block G c i X Y
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G

lemma Tile.dis (u : Tile c i e) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun x hx hy => u.s.col x hy (u.s.row x hx)

lemma Tile.edge (u : Tile c i e) (t) :
    e.src t ∈ Y ∧ e.dst t ∉ X ∪ Y ∧ G.Adj (e.src t) (e.dst t) := by
  obtain ⟨h,a,g⟩ := mem_exits.mp (e.port t)
  refine ⟨h,?_,g⟩
  intro r
  rcases Finset.mem_union.mp r with z|z
  · contradiction
  · have := u.s.col _ h
    have := u.s.col _ z
    have := c.valid g
    omega

lemma Tile.flip (u : Tile c i e) {x y} (hx : x ∈ Y) (hy : y ∈ X ∪ Y)
    (g : G.Adj x y) : y ∈ X := by
  rcases Finset.mem_union.mp hy with v|v
  · exact v
  · have := u.s.col _ hx
    have := u.s.col _ v
    have := c.valid g
    omega

structure Loc (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) : Prop where
  adj : ∀ x ∈ D, G.Adj x (m x)
  rev : ∀ x ∈ D, m x ∈ D → m (m x) = x

def onPort (e : Ends G X Y) (m : MapV n) (t : Port) := m (e.src t) = e.dst t
def Marks (e : Ends G X Y) (m : MapV n) (r : Port → Prop) :=
  ∀ t, onPort e m t ↔ r t
def two (j a : I) := fun t => t = K j ∨ t = A a
def rest (j : I) := fun t => ∃ k, k ≠ j ∧ t = K k
def Apart (D : Finset (Fin n)) (m b : MapV n) := ∀ x ∈ D, m x ≠ b x
def Shut (D : Finset (Fin n)) (f : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, f x ∈ D → (T x ↔ T (f x))
def ClosedAt (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → m x ≠ y → (T x ↔ T y)

variable {m b g : MapV n}
lemma Tile.leave (u : Tile c i e) (hm : Loc G (X ∪ Y) m)
    {x} (hx : x ∈ X ∪ Y) (h : m x ∉ X ∪ Y) :
    ∃ t, x = e.src t ∧ m x = e.dst t := by
  have a := hm.adj x hx
  have hy : x ∈ Y := (Finset.mem_union.mp hx).resolve_left fun he =>
    h (Finset.mem_union_right _ (u.s.adj x he _ a))
  have o := mem_exits.mpr (show x ∈ Y ∧ m x ∉ X ∧ G.Adj x (m x) from
    ⟨hy,fun z => h (Finset.mem_union_left _ z),a⟩)
  rcases e.cover u.s u.reg o with ⟨i,h₁,h₂⟩|⟨j,h₁,h₂⟩
  · exact ⟨A i,h₁,h₂⟩
  · exact ⟨K j,h₁,h₂⟩

lemma Tile.start (u : Tile c i e) (k a : I) (ne : e.link k ≠ e.spoke a) :
    ∃ m, Loc G (X ∪ Y) m ∧ Marks e m (two k a) := by
  have l := u.edge (K k)
  have s := u.edge (A a)
  let r := e.src (K k)
  let z := e.src (A a)
  let B := Y \ {r,z}
  obtain ⟨f,hf⟩ := u.s.matching u.reg u.big l.1 s.1 ne
  let m := fun x => if hx : x ∈ X then (f ⟨x,hx⟩).val else
    if hb : x ∈ B then (f.symm ⟨x,hb⟩).val else if x = r then e.dst (K k) else e.dst (A a)
  have row (x : X) : m x.val = (f x).val := by simp [m,x.property]
  have col (y : B) : m y.val = (f.symm y).val := by
    have no := Finset.disjoint_right.mp u.dis (Finset.mem_sdiff.mp y.property).1
    simp [m,no,y.property]
  have rr : m r = e.dst (K k) := by
    have no : r ∉ X := Finset.disjoint_right.mp u.dis l.1
    simp [m,no,B]
  have zz : m z = e.dst (A a) := by
    have no : z ∉ X := Finset.disjoint_right.mp u.dis s.1
    simp [m,no,B,show z ≠ r from Ne.symm ne]
  have info (x) (hx : x ∈ X ∪ Y) :
      G.Adj x (m x) ∧ (m x ∈ X ∪ Y → m (m x) = x) ∧
      (m x ∉ X ∪ Y → x = r ∨ x = z) := by
    by_cases h : x ∈ X
    · let v : X := ⟨x,h⟩
      rw [show m x = (f v).val from row v]
      refine ⟨hf v,fun _ => ?_,fun d => (d (Finset.mem_union_right _
        (Finset.mem_sdiff.mp (f v).property).1)).elim⟩
      exact (col (f v)).trans (congrArg Subtype.val (f.symm_apply_apply v))
    by_cases h' : x ∈ B
    · let w : B := ⟨x,h'⟩
      rw [show m x = (f.symm w).val from col w]
      refine ⟨?_,fun _ => (row (f.symm w)).trans (congrArg Subtype.val (f.apply_symm_apply w)),
        fun d => (d (Finset.mem_union_left _ (f.symm w).property)).elim⟩
      have := (hf (f.symm w)).symm
      rw [f.apply_symm_apply] at this
      exact this
    have hz : x ∈ ({r,z} : Finset (Fin n)) := by
      by_contra hn
      exact h' (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left h,hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h₁|h₁
    · rw [h₁,rr]
      exact ⟨l.2.2,fun b => (l.2.1 b).elim,fun _ => Or.inl rfl⟩
    · rw [h₁,zz]
      exact ⟨s.2.2,fun b => (s.2.1 b).elim,fun _ => Or.inr rfl⟩
  refine ⟨m,⟨fun x hx => (info x hx).1,fun x hx => (info x hx).2.1⟩,?_⟩
  intro t
  constructor
  · intro h
    have ht := u.edge t
    unfold onPort at h
    rcases (info _ (Finset.mem_union_right _ ht.1)).2.2 (by rw [h]; exact ht.2.1) with v|v
    · exact Or.inl (Ends.inj v (h.symm.trans ((congrArg m v).trans rr)))
    · exact Or.inr (Ends.inj v (h.symm.trans ((congrArg m v).trans zz)))
  · rintro (rfl|rfl)
    · exact rr
    · exact zz

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

lemma chain (D : Finset (Fin n)) (f r : MapV n)
    (fr : ∀ x ∈ D, f x ∈ D → r (f x) = x)
    (rf : ∀ x ∈ D, r x ∈ D → f (r x) = x)
    (a) (ha : a ∈ D) (start : r a ∉ D) :
    ∃ (T : Fin n → Prop) (z : Fin n), Shut D f T ∧ Shut D r T ∧
      (∀ y ∈ D, r y ∉ D → (T y ↔ y = a)) ∧
      z ∈ D ∧ f z ∉ D ∧ (∀ y ∈ D, f y ∉ D → (T y ↔ y = z)) := by
  let T (x : Fin n) := ∀ U : Fin n → Prop, U a → (∀ y ∈ D, U y → f y ∈ D → U (f y)) → U x
  have ta : T a := fun _ h _ => h
  have step (y) (hy : y ∈ D) (ty : T y) (h : f y ∈ D) : T (f y) :=
    fun U h₀ s => s y hy (ty U h₀ s) h
  have prev (x) (tx : T x) : x = a ∨ (r x ∈ D ∧ T (r x)) := by
    have d := tx (fun y => T y ∧ (y = a ∨ (r y ∈ D ∧ T (r y))))
      ⟨ta,Or.inl rfl⟩ (fun y hy ty h => ⟨step y hy ty.1 h,Or.inr (by rw [fr y hy h]; exact ⟨hy,ty.1⟩)⟩)
    exact d.2
  have fs : Shut D f T := by
    intro x hx h
    refine ⟨fun tx => step x hx tx h,fun tx => ?_⟩
    have v := prev _ tx
    rw [fr x hx h] at v
    exact (v.resolve_left fun eq => start (by rw [← eq, fr x hx h]; exact hx)).2
  have rs : Shut D r T := by
    intro x hx h
    have d := fs _ h (by rw [rf x hx h]; exact hx)
    rw [rf x hx h] at d
    exact d.symm
  let A := D.filter T
  let B := A.filter (fun y => f y ∈ D)
  have ah : a ∈ A := Finset.mem_filter.mpr ⟨ha,ta⟩
  have eq : B.image f = A.erase a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hy
      obtain ⟨yd,ty⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => start (by rw [← e,fr y yd hf];exact yd),
        Finset.mem_filter.mpr ⟨hf,step y yd ty hf⟩⟩
    · intro h
      obtain ⟨ne,yn⟩ := Finset.mem_erase.mp h
      obtain ⟨xd,tx⟩ := Finset.mem_filter.mp yn
      obtain ⟨rd,tr⟩ := (prev x tx).resolve_left ne
      exact Finset.mem_image.mpr ⟨r x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨rd,tr⟩,by rw [rf x xd rd];exact xd⟩,rf x xd rd⟩
  have left (x) (hx : x ∈ B) : r (f x) = x := by
    obtain ⟨d,h⟩ := Finset.mem_filter.mp hx
    exact fr x (Finset.mem_filter.mp d).1 h
  have card : (A \ B).card = 1 := by
    have g := congrArg Finset.card eq
    rw [Finset.card_image_of_injOn (fun x hx y hy e =>
      (left x hx).symm.trans ((congrArg r e).trans (left y hy))),Finset.card_erase_of_mem ah] at g
    rw [Finset.card_sdiff_of_subset (show B ⊆ A from Finset.filter_subset _ _)]
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨_,ah⟩)
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mem (x) : (x ∈ D ∧ T x) ∧ f x ∉ D ↔ x = z := by
    have h : x ∈ A \ B ↔ x = z := by rw [hz]; exact Finset.mem_singleton
    simp [B,A] at h
    tauto
  obtain ⟨⟨zd,tz⟩,fz⟩ := (mem z).mpr rfl
  refine ⟨T,z,fs,rs,?_,zd,fz,?_⟩
  · intro y _ h
    exact ⟨fun ty => (prev y ty).resolve_right (fun k => h k.1),fun e => e.symm ▸ ta⟩
  · intro y hy h
    exact ⟨fun ty => (mem y).mp ⟨⟨hy,ty⟩,h⟩,fun e => e.symm ▸ tz⟩

lemma Tile.flip' (u : Tile c i e) {x y} (hx : x ∈ X ∪ Y) (hy : y ∈ X ∪ Y)
    (a : G.Adj x y) : (x ∈ X ↔ y ∉ X) := by
  refine ⟨fun h => Finset.disjoint_right.mp u.dis (u.s.adj x h y a),fun h => ?_⟩
  exact u.flip ((Finset.mem_union.mp hy).resolve_left h) hx a.symm

lemma Tile.walk (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g) :
    ∀ x ∈ X ∪ Y, (if x ∈ X then b x else g x) ∈ X ∪ Y →
      (fun z => if z ∈ X then g z else b z) (if x ∈ X then b x else g x) = x := by
  intro x hx h
  by_cases k : x ∈ X
  · rw [if_pos k] at h ⊢
    exact (if_neg ((u.flip' hx h (l.adj x hx)).mp k)).trans (l.rev x hx h)
  · rw [if_neg k] at h ⊢
    exact (if_pos (not_not.mp (mt (u.flip' hx h (r.adj x hx)).mpr k))).trans (r.rev x hx h)

lemma Tile.segment (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g)
    {t} (ht : onPort e b t) :
    ∃ (T : Fin n → Prop) (s : Port), Shut (X ∪ Y) b T ∧ Shut (X ∪ Y) g T ∧
      (∀ p, onPort e b p → (T (e.src p) ↔ p = t)) ∧ onPort e g s ∧
      ∀ p, onPort e g p → (T (e.src p) ↔ p = s) := by
  let f (x) := if x ∈ X then b x else g x
  let h (x) := if x ∈ X then g x else b x
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have nx (p) := Finset.disjoint_right.mp u.dis (u.edge p).1
  have eh (p) : h (e.src p) = b (e.src p) := if_neg (nx p)
  have ef (p) : f (e.src p) = g (e.src p) := if_neg (nx p)
  obtain ⟨T,z,fs,hs,first,zd,out,last⟩ :=
    chain (X ∪ Y) f h (u.walk l r) (u.walk r l) _ (mem t)
      (by rw [eh,show b _ = _ from ht]; exact (u.edge t).2.1)
  have no : z ∉ X := by
    intro hy
    apply out
    rw [show f z = b z from if_pos hy]
    exact Finset.mem_union_right _ (u.s.adj z hy _ (l.adj z zd))
  rw [show f z = g z from if_neg no] at out
  obtain ⟨s,rfl,gs⟩ := u.leave r zd out
  have imp (p q) (hp : onPort e g p) (hq : onPort e g q) (v : e.src p = e.src q) : p = q :=
    Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg g v).trans hq))
  refine ⟨T,s,?_,?_,?_,gs,?_⟩
  · intro x hx hb
    by_cases k : x ∈ X
    · have eq : f x = b x := if_pos k
      rw [← eq] at hb ⊢
      exact fs x hx hb
    · have eq : h x = b x := if_neg k
      rw [← eq] at hb ⊢
      exact hs x hx hb
  · intro x hx hg
    by_cases k : x ∈ X
    · have eq : h x = g x := if_pos k
      rw [← eq] at hg ⊢
      exact hs x hx hg
    · have eq : f x = g x := if_neg k
      rw [← eq] at hg ⊢
      exact fs x hx hg
  · intro p hp
    have d := first _ (mem p) (by rw [eh,show b _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨fun v => Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg b v).trans ht)),congrArg e.src⟩
  · intro p hp
    have d := last _ (mem p) (by rw [ef,show g _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨imp p s hp gs,congrArg e.src⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

lemma Tile.only (u : Tile c i e) (l : Loc G (X ∪ Y) m)
    {t p} (ne : t ≠ p) (ht : onPort e m t) (hp : onPort e m p) :
    ∀ q, onPort e m q ↔ q = t ∨ q = p := by
  let B := X.image m
  have row (x) (hx : x ∈ X) := u.s.adj x hx _ (l.adj x (Finset.mem_union_left _ hx))
  have sub : B ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact row x hx
  have bk (x) (hx : x ∈ X) := l.rev x (Finset.mem_union_left _ hx)
    (Finset.mem_union_right _ (row x hx))
  have eq : B.card = X.card := Finset.card_image_of_injOn fun x hx y hy d =>
    (bk x hx).symm.trans ((congrArg m d).trans (bk y hy))
  have out (z) (hz : onPort e m z) : e.src z ∈ Y \ B := by
    refine Finset.mem_sdiff.mpr ⟨(u.edge z).1,?_⟩
    intro a
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp a
    apply (u.edge z).2.1
    unfold onPort at hz
    rw [← hz,← h,bk x hx]
    exact Finset.mem_union_left _ hx
  have inj (q r) (hq : onPort e m q) (hr : onPort e m r) (d : e.src q = e.src r) :=
    Ends.inj d (Eq.trans (Eq.symm hq) ((congrArg m d).trans hr))
  have pair : ({e.src t,e.src p} : Finset (Fin n)) = Y \ B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact out t ht
      · exact out p hp
    · rw [Finset.card_sdiff_of_subset sub,eq,u.s.size,
        Finset.card_pair (fun d => ne (inj t p ht hp d))]
      omega
  intro q
  constructor
  · intro h
    have := out q h
    rw [← pair,Finset.mem_insert,Finset.mem_singleton] at this
    exact this.imp (inj q t h ht) (inj q p h hp)
  · rintro (rfl|rfl) <;> assumption

structure Trio (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m b g : MapV n) : Prop where
  l : Loc G D m
  r : Loc G D b
  s : Loc G D g
  ab : Apart D m b
  ag : Apart D m g
  bg : Apart D b g
  all : ∀ x ∈ D, ∀ y, G.Adj x y → m x = y ∨ b x = y ∨ g x = y

lemma Trio.symm (h : Trio G D m b g) : Trio G D m g b :=
  ⟨h.l,h.s,h.r,h.ag,h.ab,fun x hx => (h.bg x hx).symm,
    fun x hx y a => (h.all x hx y a).imp_right Or.symm⟩

lemma Trio.next (h : Trio G D m b g) : Trio G D b m g :=
  ⟨h.r,h.l,h.s,fun x hx => (h.ab x hx).symm,h.bg,h.ag,
    fun x hx y a => by have := h.all x hx y a; tauto⟩

lemma Trio.closed (h : Trio G D m b g) {T} (s : Shut D b T) (t : Shut D g T) :
    ClosedAt G D m T := by
  intro x hx y hy a n
  rcases (h.all x hx y a).resolve_left n with rfl|rfl
  · exact s x hx hy
  · exact t x hx hy

lemma Trio.flip (h : Trio G D m b g) {T} (cl : ClosedAt G D m T) :
    Trio G D m (fun x => if T x then b x else g x) (fun x => if T x then g x else b x) := by
  have make {b g} (h : Trio G D m b g) :
      Loc G D (fun x => if T x then b x else g x) := by
    constructor
    · intro x hx
      split
      · exact h.r.adj x hx
      · exact h.s.adj x hx
    · intro x hx d
      by_cases a : T x
      · rw [if_pos a] at d ⊢
        rw [if_pos ((cl x hx _ d (h.r.adj x hx) (h.ab x hx)).mp a),h.r.rev x hx d]
      · rw [if_neg a] at d ⊢
        rw [if_neg (mt (cl x hx _ d (h.s.adj x hx) (h.ag x hx)).mpr a),h.s.rev x hx d]
  refine ⟨h.l,make h,make h.symm,?_,?_,?_,?_⟩
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.bg x hx | exact (h.bg x hx).symm
  · intro x hx y a
    have := h.all x hx y a
    split <;> tauto

lemma Tile.chooseMark (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (n : ¬ onPort e m t) :
    ∃ b' g', Trio G (X ∪ Y) m b' g' ∧ onPort e b' t := by
  have a := u.edge t
  rcases (h.all _ (Finset.mem_union_right _ a.1) _ a.2.2).resolve_left n with r|r
  · exact ⟨_,_,h,r⟩
  · exact ⟨_,_,h.symm,r⟩

lemma Tile.switch (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {T} (cl : ClosedAt G (X ∪ Y) m T)
    {t p} (ht : ¬ onPort e m t) (hp : ¬ onPort e m p)
    (tt : T (e.src t)) (np : ¬ T (e.src p)) :
    ∃ b' g', Trio G (X ∪ Y) b' m g' ∧ Marks e b' (fun q => q = t ∨ q = p) := by
  have ne : t ≠ p := by rintro rfl; contradiction
  obtain ⟨b₀,g₀,h₀,r⟩ := u.chooseMark h ht
  have a := u.edge p
  rcases (h₀.all _ (Finset.mem_union_right _ a.1) _ a.2.2).resolve_left hp with f|f
  · exact ⟨_,_,h₀.next,u.only h₀.r ne r f⟩
  · have h' := h₀.flip cl
    refine ⟨_,_,h'.next,u.only h'.r ne ?_ ?_⟩
    · dsimp only [onPort]
      rw [if_pos tt]; exact r
    · dsimp only [onPort]
      rw [if_neg np]; exact f

def Route (G : SimpleGraph (Fin n)) {X Y} (e : Ends G X Y)
    (m : MapV n) (p q : Port) : Prop :=
  ∃ T : Fin n → Prop, ClosedAt G (X ∪ Y) m T ∧
    ∀ z, ¬ onPort e m z → (T (e.src z) ↔ z = p ∨ z = q)

lemma Tile.route (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (ht : onPort e b t) :
    ∃ s, s ≠ t ∧ ¬ onPort e m s ∧ ¬ onPort e b s ∧ Route G e m t s := by
  obtain ⟨T,s,bs,gs,first,sg,last⟩ := u.segment h.r h.s ht
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have ns : ¬ onPort e b s := fun d => h.bg _ (mem s) (Eq.trans d (Eq.symm sg))
  refine ⟨s,fun v => ns (v.symm ▸ ht),fun d => h.ag _ (mem s) (Eq.trans d (Eq.symm sg)),
    ns,T,h.closed bs gs,?_⟩
  intro z nz
  constructor
  · intro a
    rcases (h.all _ (mem z) _ (u.edge z).2.2).resolve_left nz with f|f
    · exact Or.inl ((first z f).mp a)
    · exact Or.inr ((last z f).mp a)
  · rintro (rfl|rfl)
    · exact (first _ ht).mpr rfl
    · exact (last _ sg).mpr rfl
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
lemma four {x y z a : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : a ≠ x) (ay : a ≠ y) : a = z := by revert x y z a; decide

lemma ClosedAt.neg {T} (h : ClosedAt G D m T) :
    ClosedAt G D m (fun x => ¬ T x) :=
  fun x hx y hy a k => not_congr (h x hx y hy a k)

lemma Marks.lk {j a : I} (h : Marks e m (two j a)) (k : I) :
    onPort e m (K k) ↔ k = j := by rw [h]; simp [two,K,A]
lemma Marks.sp {j a : I} (h : Marks e m (two j a)) (k : I) :
    onPort e m (A k) ↔ k = a := by rw [h]; simp [two,K,A]

def Flat (e : Ends G X Y) (j a : I) :=
  ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a) ∧
  ∃ T : Fin n → Prop, ClosedAt G (X ∪ Y) m T ∧
    (∀ k, k ≠ j → T (e.link k)) ∧ ∀ z, z ≠ a → ¬ T (e.spoke z)

def Mixed (e : Ends G X Y) (j a : I) (p : Equiv.Perm I) :=
  p j = a ∧ ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a) ∧
    ∀ k, k ≠ j → Route G e m (K k) (A (p k))

def Pure (e : Ends G X Y) (j a : I) :=
  ∃ m, Loc G (X ∪ Y) m ∧ Marks e m (rest j) ∧ Route G e m (K j) (A a)

lemma flat_of_route {j a k l : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (lk : l ≠ k) (lj : l ≠ j)
    (path : Route G e m (K k) (K l)) : Flat e j a := by
  obtain ⟨T,cl,d⟩ := path
  refine ⟨m,b,g,h,marks,T,cl,?_,?_⟩
  · intro z nz
    apply (d (K z) (mt (marks.lk z).mp nz)).mpr
    by_cases v : z = k
    · exact Or.inl (congrArg K v)
    exact Or.inr (congrArg K (four kj.symm lj.symm (Ne.symm lk) nz v))
  · intro z nz h
    have := (d (A z) (mt (marks.sp z).mp nz)).mp h
    simp [A,K] at this

lemma mixed_of_route {j a k z : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (za : z ≠ a)
    (path : Route G e m (K k) (A z)) :
    ∃ p, Mixed e j a p ∧ p k = z := by
  let q := Equiv.swap j a
  let p := q.trans (Equiv.swap (q k) z)
  have ja : q j = a := Equiv.swap_apply_left _ _
  have ka : q k ≠ a := ja ▸ q.injective.ne kj
  have pj : p j = a := by
    change Equiv.swap (q k) z (q j) = a
    rw [ja,Equiv.swap_apply_of_ne_of_ne ka.symm za.symm]
  have pk : p k = z := Equiv.swap_apply_left _ _
  refine ⟨p,⟨pj,m,b,g,h,marks,?_⟩,pk⟩
  intro l lj
  by_cases lk : l = k
  · rw [lk,pk]; exact path
  obtain ⟨T,cl,mem⟩ := path
  refine ⟨_,cl.neg,?_⟩
  intro t nt
  rw [mem t nt]
  rcases t with x|x
  · have xj := mt (marks.lk x).mpr nt
    simp only [A,K,reduceCtorEq,Sum.inl.injEq,or_false]
    exact ⟨fun ne => four kj.symm lj.symm (Ne.symm lk) xj ne,fun v => v ▸ lk⟩
  · have xa := mt (marks.sp x).mpr nt
    have la : p l ≠ a := pj ▸ p.injective.ne lj
    have lz : p l ≠ z := pk ▸ p.injective.ne lk
    simp only [A,K,reduceCtorEq,Sum.inr.injEq,false_or]
    exact ⟨fun ne => four za.symm la.symm lz.symm xa ne,fun v => v ▸ lz⟩

lemma Tile.classify (u : Tile c i e) {j a k : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (bk : onPort e b (K k)) :
    Flat e j a ∨ ∃ p, Mixed e j a p ∧ ¬ onPort e b (A (p k)) := by
  obtain ⟨s,ne,ns,nb,r⟩ := u.route h bk
  rcases s with l|z
  · exact Or.inl (flat_of_route h marks kj (fun v => ne (congrArg K v))
      (mt (marks.lk l).mpr ns) r)
  · obtain ⟨p,f,e⟩ := mixed_of_route h marks kj (mt (marks.sp z).mpr ns) r
    exact Or.inr ⟨p,f,by rw [e];exact nb⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
def Access (e : Ends G X Y) :=
  ∀ (j a : I), e.link j ≠ e.spoke a →
    ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a)

lemma Tile.turnMixed (u : Tile c i e) {j a p} (h : Mixed e j a p) :
    ∃ z, Pure e j z ∧ z ≠ a := by
  obtain ⟨_,m,b,g,tr,mk,r⟩ := h
  obtain ⟨k,kj⟩ := exists_ne j
  obtain ⟨l,lj,lk⟩ := third j k
  obtain ⟨T,cl,d⟩ := r k kj
  have nk := mt (mk.lk k).mp kj
  have nl := mt (mk.lk l).mp lj
  have nt : ¬ T (e.src (K l)) := by
    intro ht
    have := (d _ nl).mp ht
    simp [K,A,lk] at this
  obtain ⟨f,w,tr',mf⟩ := u.switch tr cl nk nl ((d _ nk).mpr (Or.inl rfl)) nt
  have ms : Marks e f (rest j) := by
    intro x
    rw [mf]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨_,kj,rfl⟩
      · exact ⟨_,lj,rfl⟩
    · rintro ⟨z,zj,rfl⟩
      by_cases hz : z = k
      · exact Or.inl (congrArg K hz)
      exact Or.inr (congrArg K (four kj.symm lj.symm lk.symm zj hz))
  obtain ⟨s,ne,ns,nb,path⟩ := u.route tr' ((mk.lk _).mpr rfl)
  rcases s with v|v
  · exact (ns ((ms _).mpr ⟨v,fun h => ne (congrArg K h),rfl⟩)).elim
  · exact ⟨v,⟨f,tr'.l,ms,path⟩,mt (mk.sp v).mpr nb⟩

lemma Tile.turnFlat (u : Tile c i e) {j a k z} (h : Flat e j a) (kj : k ≠ j) (za : z ≠ a) :
    Flat e k z ∨ ∃ p, Mixed e k z p ∧ p j ≠ a := by
  obtain ⟨m,b,g,tr,mk,T,cl,t,n⟩ := h
  obtain ⟨f,w,tr',mf⟩ := u.switch tr cl (mt (mk.lk k).mp kj)
    (mt (mk.sp z).mp za) (t k kj) (n z za)
  rcases u.classify tr' (show Marks e f (two k z) from mf) kj.symm
    ((mk.lk j).mpr rfl) with h|⟨p,h,ne⟩
  · exact Or.inl h
  exact Or.inr ⟨p,h,mt (mk.sp _).mpr ne⟩

lemma Marks.ne {j a} (h : Marks e m (two j a)) : e.link j ≠ e.spoke a := by
  have x := (h.lk j).mpr rfl
  have y := (h.sp a).mpr rfl
  change m (e.link j) = e.far j at x
  change m (e.spoke a) = e.face a at y
  intro eq
  rw [eq,y] at x
  exact e.apart a j x

def Tile.model (u : Tile c i e) (ext : Access e) : Side where
  hit k a := e.link k = e.spoke a
  flat := Flat e
  mix := Mixed e
  pure := Pure e
  single := fun h k => e.sep (h.symm.trans k)
  available := by
    intro j a ne
    obtain ⟨m,b,g,tr,mk⟩ := ext j a ne
    obtain ⟨k,kj⟩ := exists_ne j
    obtain ⟨v,w,t,h⟩ := u.chooseMark tr (mt (mk.lk k).mp kj)
    exact (u.classify t mk kj h).imp_right fun ⟨p,z,_⟩ => ⟨p,z⟩
  free := by
    rintro j a ⟨_,_,_,_,mk,_⟩
    exact mk.ne
  fixed := fun h => h.1
  forced := by
    rintro j a k z p ⟨_,m,_,_,_,mk,r⟩ kj za eq
    obtain ⟨T,_,d⟩ := r k kj
    have g : T (e.link k) := (d _ (mt (mk.lk k).mp kj)).mpr (Or.inl rfl)
    rw [eq] at g
    have := (d _ (mt (mk.sp z).mp za)).mp g
    simpa [A,K,eq_comm] using this
  separate := by
    rintro j a k z ⟨_,_,_,_,_,_,_,t,n⟩ kj za eq
    exact n z za (eq ▸ t k kj)
  distinct := by
    rintro j a k l ⟨p,_,m,_,_,_,mk,r⟩ kl kj lj ⟨ka,la⟩
    obtain ⟨T,_,d⟩ := r k kj
    have g : T (e.link k) := (d _ (mt (mk.lk k).mp kj)).mpr (Or.inl rfl)
    rw [ka,← la] at g
    have := (d _ (mt (mk.lk l).mp lj)).mp g
    simp [A,K,kl.symm] at this
  changeMix := u.turnMixed
  changeFlat := u.turnFlat
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

def Good (G : SimpleGraph (Fin n)) :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected

structure Whole (G : SimpleGraph (Fin n)) (f : MapV n) : Prop where
  adj : ∀ x, G.Adj x (f x)
  rev : ∀ x, f (f x) = x

lemma Whole.residual (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    ∃ F : SimpleGraph (Fin n),
      (∀ x y, F.Adj x y ↔ G.Adj x y ∧ m x ≠ y) ∧
      ∀ x, (F.neighborSet x).ncard = 2 := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ m x ≠ y
      symm := ⟨fun x y a => ⟨a.1.symm,fun eq => a.2 (by rw [← eq,h.rev])⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  refine ⟨F,fun _ _ => Iff.rfl,?_⟩
  intro x
  have eq : F.neighborSet x = G.neighborSet x \ {m x} := by
    ext y
    exact and_congr_right fun _ => ne_comm
  rw [eq,Set.ncard_sdiff_singleton_of_mem (show m x ∈ G.neighborSet x from h.adj x),reg]

lemma Whole.constant (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ok : Good G) {T : Fin n → Prop}
    (cl : ∀ x y, G.Adj x y → m x ≠ y → (T x ↔ T y)) (a b) : T a ↔ T b := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have co := ok F (fun _ _ z => ((eq _ _).mp z).1) d
  obtain ⟨p⟩ := co a b
  induction p with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    obtain ⟨h,n⟩ := (eq _ _).mp e
    exact (cl _ _ h n).trans ih

lemma pick (c : G.Coloring (Fin 2)) {F : SimpleGraph (Fin n)}
    (sub : F ≤ G) (reg : ∀ x, (F.neighborSet x).ncard = 2) :
    ∃ b g : MapV n, Whole F b ∧ Whole F g ∧ ∀ x, ∀ y, F.Adj x y → b x = y ∨ g x = y := by
  obtain ⟨s,t,bs⟩ := (show G.IsBipartite from ⟨c⟩).exists_isBipartiteWith
  have bf : F.IsBipartiteWith s t := ⟨bs.disjoint,fun _ _ e => bs.mem_of_adj (sub e)⟩
  obtain ⟨M,hm⟩ := exists_perfectMatching_of_regular_bipartite bf (by decide : 1 ≤ 2) reg
  have del := delete_matching_regular M hm reg
  let R : SimpleGraph (Fin n) :=
    { Adj := fun x y => F.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun k => h.2 k.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have rb : R.IsBipartiteWith s t := ⟨bf.disjoint,fun _ _ e => bf.mem_of_adj e.1⟩
  have rg : ∀ x, (R.neighborSet x).ncard = 1 := del.2.1
  obtain ⟨N,hn⟩ := exists_perfectMatching_of_regular_bipartite rb (by decide : 1 ≤ 1) rg
  rw [Subgraph.isPerfectMatching_iff] at hm hn
  let b := fun x => (hm x).choose
  let g := fun x => (hn x).choose
  have ba (x) : M.Adj x (b x) := (hm x).choose_spec.1
  have ga (x) : N.Adj x (g x) := (hn x).choose_spec.1
  refine ⟨b,g,⟨fun x => M.adj_sub (ba x),fun x => (hm _).unique (ba _) (ba x).symm⟩,
    ⟨fun x => (N.adj_sub (ga x)).1,fun x => (hn _).unique (ga _) (ga x).symm⟩,?_⟩
  intro x y e
  by_cases a : M.Adj x y
  · exact Or.inl ((hm x).unique (ba x) a)
  exact Or.inr ((Set.ncard_le_one (Set.toFinite _)).mp (rg x).le _ (N.adj_sub (ga x)) y ⟨e,a⟩)

lemma Whole.trio (h : Whole G m) (c : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset (Fin n))
    {l : MapV n} (agree : ∀ x ∈ D, m x = l x) :
    ∃ b g, Trio G D l b g := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have sub : F ≤ G := fun _ _ z => ((eq _ _).mp z).1
  obtain ⟨b,g,hb,hg,all⟩ := pick c sub d
  have dis (x) : b x ≠ g x := by
    intro e
    have le : F.neighborSet x ⊆ {g x} := by
      intro y a
      rcases all x y a with z|z
      · exact z.symm.trans e
      · exact z.symm
    have := Set.ncard_le_ncard le
    rw [d,Set.ncard_singleton] at this
    omega
  refine ⟨b,g,⟨fun x hx => by rw [← agree x hx];exact h.adj x,?_⟩,
    ⟨fun x _ => sub (hb.adj x),fun x _ _ => hb.rev x⟩,
    ⟨fun x _ => sub (hg.adj x),fun x _ _ => hg.rev x⟩,?_,?_,fun x _ => dis x,?_⟩
  · intro x hx y
    rw [← agree _ y,← agree _ hx,h.rev]
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hb.adj x)).2
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hg.adj x)).2
  · intro x hx y e
    rw [← agree _ hx]
    by_cases v : m x = y
    · exact Or.inl v
    exact Or.inr (all x y ((eq _ _).mpr ⟨e,v⟩))

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

structure Frame (c : G.Coloring (Fin 2)) (i j : Fin 2) (S : Finset (Fin n))
    (e : Ends G X Y) (d : Ends G Z W) : Prop where
  part : Split G c i j X Y Z W S
  ring : Ring G c i j S e.face d.face
  ed : e.far = d.link
  de : d.far = e.link
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G
  good : Good G

lemma Frame.symm (h : Frame c i j S e d) : Frame c j i S d e where
  part := h.part.symm
  ring := ⟨h.ring.mb,h.ring.ma,h.ring.cb,h.ring.ca,h.ring.ib,h.ring.ia,
    fun x hx => (h.ring.all x hx).symm,fun _ _ g => (h.ring.adj _ _ g.symm).symm⟩
  ed := h.de
  de := h.ed
  reg := h.reg
  big := h.big
  good := h.good

lemma Frame.tile (h : Frame c i j S e d) : Tile c i e := ⟨h.part.left,h.reg,h.big⟩

lemma Frame.cases (h : Frame c i j S e d) (x : Fin n) :
    x ∈ X ∪ Y ∨ x ∈ Z ∪ W ∨ (∃ a, x = e.face a) ∨ ∃ b, x = d.face b := by
  have hx : x ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := h.part.cover ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hx with l|r
  · rcases Finset.mem_union.mp l with t|t
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
  exact Or.inr (Or.inr (h.ring.all x r))

lemma Frame.ne (h : Frame c i j S e d) (a b) : e.face a ≠ d.face b := by
  intro k
  exact h.part.ne ((h.ring.ca a).symm.trans ((congrArg c k).trans (h.ring.cb b)))

lemma Frame.install (h : Frame c i j S e d) {α : Type}
    (l r : Fin n → α) (a b : I → α) :
    ∃ f : Fin n → α, (∀ x ∈ X ∪ Y, f x = l x) ∧ (∀ x ∈ Z ∪ W, f x = r x) ∧
      (∀ k, f (e.face k) = a k) ∧ (∀ k, f (d.face k) = b k) := by
  let f (x : Fin n) := if x ∈ X ∪ Y then l x else if x ∈ Z ∪ W then r x else
    if u : ∃ k, x = e.face k then a u.choose else
    if v : ∃ k, x = d.face k then b v.choose else l x
  have no (x) (hx : x ∈ S) : x ∉ X ∪ Y ∧ x ∉ Z ∪ W := by
    have := Finset.disjoint_right.mp h.part.outside hx
    simpa [not_or,and_assoc] using this
  refine ⟨f,fun x hx => if_pos hx,?_,?_,?_⟩
  · intro x hx
    unfold f
    rw [if_neg (Finset.disjoint_right.mp h.part.apart hx),if_pos hx]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.ma k)
    have z : ∃ j, e.face k = e.face j := ⟨k,rfl⟩
    unfold f
    rw [if_neg l',if_neg r',dif_pos z,← h.ring.ia z.choose_spec]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.mb k)
    have z : ∃ j, d.face k = d.face j := ⟨k,rfl⟩
    have v : ¬ ∃ j, d.face k = e.face j := fun ⟨j,w⟩ => h.ne j k w.symm
    unfold f
    rw [if_neg l',if_neg r',dif_neg v,dif_pos z,← h.ring.ib z.choose_spec]

lemma Frame.sp (h : Frame c i j S e d) (a) : e.spoke a ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (A a)).1

lemma Frame.lk (h : Frame c i j S e d) (k) : e.link k ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (K k)).1

lemma Frame.adj (h : Frame c i j S e d) (a) : G.Adj (e.face a) (e.spoke a) :=
  (h.tile.edge (A a)).2.2.symm

lemma Frame.notFace (h : Frame c i j S e d) (a b) : e.spoke a ≠ d.face b :=
  fun eq => Finset.disjoint_left.mp h.part.outside
    (Finset.mem_union_left _ (h.sp a)) (eq.symm ▸ h.ring.mb b)

lemma Frame.neighbors (h : Frame c i j S e d) (a) {x} (adj : G.Adj (e.face a) x) :
    x = e.spoke a ∨ ∃ b, b ≠ a ∧ x = d.face b := by
  obtain ⟨b,ba⟩ := exists_ne a
  obtain ⟨z,za,zb⟩ := third a b
  have s : ({e.spoke a,d.face b,d.face z} : Set (Fin n)) ⊆ G.neighborSet (e.face a) := by
    rintro y (rfl|rfl|rfl)
    · exact h.adj a
    · exact h.ring.adj _ _ ba.symm
    · exact h.ring.adj _ _ za.symm
  have eq := Set.eq_of_subset_of_ncard_le s (by
    rw [h.reg,Set.ncard_eq_three.mpr ⟨_,_,_,h.notFace a b,h.notFace a z,
      h.ring.ib.ne zb.symm,rfl⟩])
  have mem : x ∈ ({e.spoke a,d.face b,d.face z} : Set (Fin n)) := eq.symm ▸
    (show x ∈ G.neighborSet (e.face a) from adj)
  rcases mem with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_,ba,rfl⟩
  · exact Or.inr ⟨_,za,rfl⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
variable {l r : Port → Prop} {p q : I → I}

structure Wire (l r : Port → Prop) (p q : I → I) : Prop where
  agree : ∀ k, l (K k) ↔ r (K k)
  fwd : ∀ a, ¬ l (A a) → a ≠ p a ∧ ¬ r (A (p a)) ∧ q (p a) = a
  back : ∀ a, ¬ r (A a) → a ≠ q a ∧ ¬ l (A (q a)) ∧ p (q a) = a

lemma Wire.symm (w : Wire l r p q) : Wire r l q p :=
  ⟨fun k => (w.agree k).symm,w.back,w.fwd⟩

structure Laid (e : Ends G X Y) (d : Ends G Z W) (m : MapV n)
    (l : Port → Prop) (p : I → I) (f : MapV n) : Prop where
  loc : Loc G (X ∪ Y) m
  mark : Marks e m l
  same : ∀ x ∈ X ∪ Y, f x = m x
  spoke : ∀ a, l (A a) → f (e.face a) = e.spoke a
  face : ∀ a, ¬ l (A a) → f (e.face a) = d.face (p a)

variable {f : MapV n}

lemma Laid.interior (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q)
    (x) (hx : x ∈ X ∪ Y) : G.Adj x (f x) ∧ f (f x) = x := by
  rw [u.same x hx]
  refine ⟨u.loc.adj x hx,?_⟩
  by_cases internal : m x ∈ X ∪ Y
  · rw [u.same _ internal,u.loc.rev x hx internal]
  obtain ⟨t,rfl,ht⟩ := h.tile.leave u.loc hx internal
  have a := (u.mark t).mp ht
  rw [ht]
  rcases t with k|k
  · have g := (v.mark (K k)).mpr ((w.agree k).mp a)
    change b (d.link k) = d.far k at g
    change f (e.far k) = e.link k
    rw [h.ed,v.same _ (h.symm.lk k),g,h.de]
  · exact u.spoke k a

lemma Laid.outer (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q) (a) :
    G.Adj (e.face a) (f (e.face a)) ∧ f (f (e.face a)) = e.face a := by
  by_cases k : l (A a)
  · rw [u.spoke a k,u.same _ (h.sp a)]
    exact ⟨h.adj a,(u.mark (A a)).mpr k⟩
  · obtain ⟨ne,no,rev⟩ := w.fwd a k
    rw [u.face a k,v.face _ no,rev]
    exact ⟨h.ring.adj _ _ ne,rfl⟩

lemma Frame.join (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l)
    (v : Loc G (Z ∪ W) b) (mv : Marks d b r) :
    ∃ f, Whole G f ∧ Laid e d m l p f ∧ Laid d e b r q f := by
  obtain ⟨f,hm,hb,hp,hq⟩ := h.install m b
    (fun a => if l (A a) then e.spoke a else d.face (p a))
    (fun a => if r (A a) then d.spoke a else e.face (q a))
  have L : Laid e d m l p f := ⟨u,mu,hm,fun a k => (hp a).trans (if_pos k),
    fun a k => (hp a).trans (if_neg k)⟩
  have R : Laid d e b r q f := ⟨v,mv,hb,fun a k => (hq a).trans (if_pos k),
    fun a k => (hq a).trans (if_neg k)⟩
  have g (x) : G.Adj x (f x) ∧ f (f x) = x := by
    rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
    · exact L.interior R h w x a
    · exact R.interior L h.symm w.symm x a
    · exact L.outer R h w k
    · exact R.outer L h.symm w.symm k
  exact ⟨_,⟨fun x => (g x).1,fun x => (g x).2⟩,L,R⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
variable {l r : Port → Prop} {p q : I → I}
variable {f : MapV n} {T U M : Fin n → Prop} {α β : I → Prop}

lemma Laid.clside (u : Laid e d m l p f) (h : Frame c i j S e d)
    (cl : ClosedAt G (X ∪ Y) m T)
    (gs : ∀ x ∈ X ∪ Y, M x = T x)
    (lk : ∀ k, ¬ l (K k) → (M (e.link k) ↔ M (e.far k)))
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (x) (hx : x ∈ X ∪ Y) (y) (a : G.Adj x y) (ne : f x ≠ y) : M x ↔ M y := by
  rw [u.same x hx] at ne
  by_cases hy : y ∈ X ∪ Y
  · rw [gs x hx,gs y hy]; exact cl x hx y hy a ne
  have v := (Finset.mem_union.mp hx).resolve_left fun b =>
    hy (Finset.mem_union_right _ (h.part.left.adj x b y a))
  have o := mem_exits.mpr (show x ∈ Y ∧ y ∉ X ∧ G.Adj x y from
    ⟨v,fun z => hy (Finset.mem_union_left _ z),a⟩)
  rcases e.cover h.part.left h.reg o with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
  · exact sp z (mt (u.mark (A z)).mpr ne)
  · exact lk z (mt (u.mark (K z)).mpr ne)

lemma Laid.clface (u : Laid e d m l p f) (h : Frame c i j S e d)
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (ring : ∀ a b, a ≠ b → (¬ l (A a) → p a ≠ b) → (M (e.face a) ↔ M (d.face b)))
    (a) (y) (v : G.Adj (e.face a) y) (ne : f (e.face a) ≠ y) : M (e.face a) ↔ M y := by
  rcases h.neighbors a v with rfl|⟨z,za,rfl⟩
  · exact (sp a (mt (u.spoke a) ne)).symm
  · exact ring a z za.symm fun g k => ne ((u.face a g).trans (congrArg d.face k))

lemma Frame.constant (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l) (v : Loc G (Z ∪ W) b) (mv : Marks d b r)
    (ct : ClosedAt G (X ∪ Y) m T) (cu : ClosedAt G (Z ∪ W) b U)
    (lk : ∀ k, ¬ l (K k) → (T (e.link k) ↔ U (d.link k)))
    (sa : ∀ a, ¬ l (A a) → (T (e.spoke a) ↔ α a))
    (sb : ∀ a, ¬ r (A a) → (U (d.spoke a) ↔ β a))
    (cycle : ∀ a b, a ≠ b → (¬ l (A a) → p a ≠ b) → (α a ↔ β b)) (z) :
    α z ↔ β z := by
  obtain ⟨f,hf,L,R⟩ := h.join w u mu v mv
  obtain ⟨M,ml,mr,ma,mb⟩ := h.install T U α β
  have ls (a) (no : ¬ l (A a)) : M (e.spoke a) ↔ M (e.face a) := by
    rw [ml _ (h.sp a),ma];exact sa a no
  have rs (a) (no : ¬ r (A a)) : M (d.spoke a) ↔ M (d.face a) := by
    rw [mr _ (h.symm.sp a),mb];exact sb a no
  have ll (k) (no : ¬ l (K k)) : M (e.link k) ↔ M (e.far k) := by
    rw [h.ed,ml _ (h.lk k),mr _ (h.symm.lk k)];exact lk k no
  have rr (k) (no : ¬ r (K k)) : M (d.link k) ↔ M (d.far k) := by
    rw [h.de,mr _ (h.symm.lk k),ml _ (h.lk k)]
    exact (lk k (mt (w.agree k).mp no)).symm
  have lr (a b) (ne : a ≠ b) (no : ¬ l (A a) → p a ≠ b) :
      M (e.face a) ↔ M (d.face b) := by rw [ma,mb]; exact cycle a b ne no
  have rl (a b) (ne : b ≠ a) (no : ¬ r (A b) → q b ≠ a) :
      M (d.face b) ↔ M (e.face a) := by
    refine (lr a b ne.symm ?_).symm
    intro g e
    obtain ⟨_,m,t⟩ := w.fwd a g
    subst b
    exact no m t
  rw [← ma,← mb]
  apply hf.constant h.reg h.good
  intro x y g ne
  rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
  · exact L.clside h ct ml ll ls x a y g ne
  · exact R.clside h.symm cu mr rr rs x a y g ne
  · exact L.clface h ls lr k y g ne
  · exact R.clface h.symm rs (fun a b => rl b a) k y g ne

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

lemma link_two (k a x : I) : two k a (K x) ↔ x = k := by simp [K,A,two]
lemma spoke_two (k a x : I) : two k a (A x) ↔ x = a := by simp [K,A,two]
lemma link_rest (k x : I) : rest k (K x) ↔ x ≠ k := by simp [K,rest]
lemma spoke_rest (k x : I) : ¬ rest k (A x) := by simp [K,A,rest]

def step (a b x : I) : I := if x = a then b else if x = b then -x-a else -x-b
def turn (a b : I) : I := if a+1 = b then 2 else 1

lemma step_ok (a b x : I) (ne : x ≠ a) :
    x ≠ step a b x ∧ step a b x ≠ b ∧ step b a (step a b x) = x := by
  revert a b x
  decide +kernel

lemma wire_two (k a b : I) : Wire (two k a) (two k b) (step a b) (step b a) := by
  constructor
  · intro j; rw [link_two,link_two]
  · intro z; rw [spoke_two,spoke_two]; exact step_ok a b z
  · intro z; rw [spoke_two,spoke_two]; exact step_ok b a z

lemma wire_rest (k a b : I) : Wire (rest k) (rest k) (fun x => x + turn a b)
    (fun x => x - turn a b) := by
  have f : ∀ a b x : I, x ≠ x + turn a b ∧ x ≠ x - turn a b := by decide +kernel
  refine ⟨fun _ => Iff.rfl,fun x _ => ⟨(f a b x).1,spoke_rest _ _,?_⟩,
    fun x _ => ⟨(f a b x).2,spoke_rest _ _,?_⟩⟩
  · exact add_sub_cancel_right _ _
  · exact sub_add_cancel _ _

lemma eq_case (a x y : I) (ne : x ≠ y) (allow : x ≠ a → step a a x ≠ y) :
    x = a ↔ y ≠ a := by
  revert a x y
  decide +kernel
lemma different_case (a b x y : I) (ab : a ≠ b) (ne : x ≠ y)
    (allow : x ≠ a → step a b x ≠ y) : x ≠ b ↔ y ≠ a := by
  revert a b x y
  decide +kernel
lemma last_case (a b x y : I) (ab : a ≠ b) (ne : x ≠ y)
    (allow : x + turn a b ≠ y) : x = a ↔ y = b := by
  revert a b x y
  decide +kernel

lemma Frame.partner (h : Frame c i j S e d) (k : I) :
    ∃ (a : I) (m : MapV n), Loc G (Z ∪ W) m ∧ Marks d m (two k a) := by
  obtain ⟨a,ne⟩ : ∃ a : I, d.link k ≠ d.spoke a := by
    by_cases v : d.link k = d.spoke 0
    · exact ⟨1,fun e => (by decide : (0:I) ≠ 1) (d.sep (v.symm.trans e))⟩
    exact ⟨0,v⟩
  exact ⟨a,h.symm.tile.start k a ne⟩

lemma Frame.access (h : Frame c i j S e d) : Access e := by
  intro k a ne
  obtain ⟨m,hm,mm⟩ := h.tile.start k a ne
  obtain ⟨b,v,hv,mv⟩ := h.partner k
  obtain ⟨f,w,l,_⟩ := h.join (wire_two k a b) hm mm hv mv
  obtain ⟨y,z,tr⟩ := w.trio c h.reg _ l.same
  exact ⟨m,y,z,tr,mm⟩

lemma Frame.no_flat (h : Frame c i j S e d) {k a} (other : d.link k ≠ d.spoke a) :
    ¬ Flat e k a := by
  rintro ⟨m,b,g,tr,mk,T,cl,t,n⟩
  obtain ⟨v,hv,mv⟩ := h.symm.tile.start k a other
  have con := h.constant (wire_two k a a) tr.l mk hv mv (U := fun _ => True)
    (α := fun x => x = a) (β := fun y => y ≠ a) cl
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun z hz => iff_of_true (t z (mt (link_two _ _ _).mpr hz)) trivial)
    (fun z hz => iff_of_false (n z (mt (spoke_two _ _ _).mpr hz)) (mt (spoke_two _ _ _).mpr hz))
    (fun z hz => iff_of_true trivial (mt (spoke_two _ _ _).mpr hz))
    (fun x y ne ok => eq_case a x y ne (fun q => ok (mt (spoke_two _ _ _).mp q))) a
  exact con.mp rfl rfl

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

lemma signals {l : Port → Prop} (mr : Marks e m l) {k a}
    (path : Route G e m (K k) (A a)) :
    ∃ T, ClosedAt G (X ∪ Y) m T ∧
      (∀ j, ¬ l (K j) → (T (e.link j) ↔ j = k)) ∧
      ∀ z, ¬ l (A z) → (T (e.spoke z) ↔ z = a) := by
  obtain ⟨T,cl,t⟩ := path
  refine ⟨T,cl,?_,?_⟩
  · intro j h
    simpa [K,A,Ends.src] using t (K j) (mt (mr _).mp h)
  · intro z h
    simpa [K,A,Ends.src] using t (A z) (mt (mr _).mp h)

lemma Frame.no_cross (h : Frame c i j S e d) {u a b k z : I} {p q : Equiv.Perm I}
    (ab : a ≠ b) (ku : k ≠ u) (za : z ≠ a) (zb : z ≠ b)
    (l : Mixed e u a p) (r : Mixed d u b q) (pk : p k = z) (qk : q k = z) : False := by
  obtain ⟨_,m₁,_,_,tr₁,mr₁,P⟩ := l
  obtain ⟨_,m₂,_,_,tr₂,mr₂,Q⟩ := r
  obtain ⟨T,ct,tl,ts⟩ := signals mr₁ (P k ku)
  obtain ⟨U,cu,ul,us⟩ := signals mr₂ (Q k ku)
  rw [pk] at ts
  rw [qk] at us
  have con := h.constant (wire_two u a b) tr₁.l mr₁ tr₂.l mr₂
    (α := fun x => x ≠ b) (β := fun y => y ≠ a) ct cu
    (fun x hx => (tl x hx).trans (ul x (mt ((wire_two u a b).agree _).mpr hx)).symm)
    (fun x hx => (ts x hx).trans ⟨fun g => g.symm ▸ zb,
      fun g => four ab za.symm zb.symm (mt (spoke_two _ _ _).mpr hx) g⟩)
    (fun y hy => (us y hy).trans ⟨fun g => g.symm ▸ za,
      fun g => four ab za.symm zb.symm g (mt (spoke_two _ _ _).mpr hy)⟩)
    (fun x y ne ok => different_case a b x y ab ne (fun q => ok (mt (spoke_two _ _ _).mp q))) a
  exact con.mp ab rfl

lemma Frame.no_opposite (h : Frame c i j S e d) {k a b : I}
    (l : Pure e k a) (r : Pure d k b) : a = b := by
  by_contra ab
  obtain ⟨m₁,tr₁,mr₁,P⟩ := l
  obtain ⟨m₂,tr₂,mr₂,Q⟩ := r
  obtain ⟨T,ct,tl,ts⟩ := signals mr₁ P
  obtain ⟨U,cu,ul,us⟩ := signals mr₂ Q
  have con := h.constant (wire_rest k a b) tr₁ mr₁ tr₂ mr₂
    (α := fun x => x = a) (β := fun y => y = b) ct cu
    (fun x hx => (tl x hx).trans (ul x hx).symm) ts us
    (fun x y ne ok => last_case a b x y ab ne (ok (spoke_rest _ _))) a
  exact ab (con.mp rfl)

theorem realisation : Realisation := by
  intro n G c i j X Y Z W S e d reg big conn part ring ed de
  have h : Frame c i j S e d := ⟨part,ring,ed,de,reg,big,conn⟩
  refine ⟨h.tile.model h.access,h.symm.tile.model h.symm.access,?_,fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩
  constructor
  · exact fun he hd => ⟨h.no_flat hd,h.symm.no_flat he⟩
  · exact fun ab ku za zb l r pk qk => h.no_cross ab ku za zb l r pk qk
  · exact fun l r => h.no_opposite l r

end Hexagon

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R1_H3_R1.H2 := by
  exact Hexagon.conditional Hexagon.realisation
