import OMAReductions.R_arxiv_2504_12095_R1_H2_R1

-- Reduction of arxiv-2504.12095.R1.H2.R1.H1
-- Credit: @ArneDeutsch
/-!
# High degree and the signs of bipartite perfect matchings

This follows the strategy of Funk, Jackson, Labbate and Sheehan for
Sheehan's conjecture. See Labbate and Romaniello, Theorems 2.2, 3.6
and Lemma 3.5 in https://www.the-ica.org/Volumes/105/Reprints/BICA2024-49-Reprint.pdf.
The cubic classification due to McCuaig and the maximality result
of Funk et al. are left as explicit hypotheses in the cases needed here.

We first reduce to degree four. In a hypothetical counterexample,
disjoint perfect matchings give a single cycle and have the same sign.
In particular, after one matching is removed all perfect matchings
of the remaining cubic graph have the same sign.

We also rule out squares and hence orders below 26 without those
hypotheses. To put two opposite edges of a square into one matching,
use Hall's theorem and transitivity of two disjoint matchings through
adjacent edges. A second matching can avoid both the first matching
and the other two edges of the square. Interchanging the two partners
in the first matching would reverse its sign.

The matching and permutation arguments draw on @bigdegenenergy's
proof of arxiv-2504.12095.R1.H1 and its adaptations in the parent.
-/

namespace HighDegree
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {s t : Set (Fin n)}

lemma graph_of_pairing (b : G.IsBipartiteWith s t) (all : s ∪ t = Set.univ)
    (p : s ≃ t) (hp : ∀ x, G.Adj x.val (p x).val) :
    ∃ P : SimpleGraph (Fin n), P ≤ G ∧ (∀ v, ∃! w, P.Adj v w) ∧
      ∀ x : s, P.Adj x.val (p x).val := by
  let P := SimpleGraph.fromRel (fun i j => ∃ x : s, i = x.val ∧ j = (p x).val)
  have sub : P ≤ G := by
    rintro i j ⟨_, ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩⟩
    · exact hp x
    · exact (hp x).symm
  have adj (x : s) : P.Adj x.val (p x).val :=
    ⟨(hp x).ne, Or.inl ⟨x,rfl,rfl⟩⟩
  have uniq (x : s) (y) (e : P.Adj x.val y) : y = (p x).val := by
    rcases e with ⟨_, ⟨z,h,rfl⟩ | ⟨z,_,h⟩⟩
    · rw [show x = z from Subtype.ext h]
    · exact (Set.disjoint_left.mp b.disjoint x.property (h.symm ▸ (p z).property)).elim
  refine ⟨P,sub,?_,adj⟩
  intro v
  have cover : v ∈ s ∪ t := all ▸ Set.mem_univ v
  rcases cover with h | h
  · exact ⟨_,adj ⟨v,h⟩,uniq ⟨v,h⟩⟩
  · obtain ⟨x,hx⟩ := p.surjective ⟨v,h⟩
    have ev := congrArg Subtype.val hx
    change (p x).val = v at ev
    subst v
    refine ⟨_,(adj x).symm,?_⟩
    intro w e
    have hw := isBipartiteWith_neighborSet_subset b.symm h (sub e)
    exact congrArg Subtype.val (p.injective
      (Subtype.ext (uniq ⟨w,hw⟩ _ e.symm).symm))

/-- Every nonempty forward-invariant subset of a color class is full. -/
lemma transitive_pair (b : G.IsBipartiteWith s t) (all : s ∪ t = Set.univ)
    (tf : TwoFactorHamiltonian G) {p q : s ≃ t}
    (hp : ∀ x, G.Adj x.val (p x).val) (hq : ∀ x, G.Adj x.val (q x).val)
    (diff : ∀ x, p x ≠ q x) (A : Set s)
    (closed : ∀ x, x ∈ A → q.symm (p x) ∈ A) (a : s) (ha : a ∈ A) :
    ∀ x, x ∈ A := by
  obtain ⟨P,ps,pm,pa⟩ := graph_of_pairing b all p hp
  obtain ⟨Q,qs,qm,qa⟩ := graph_of_pairing b all q hq
  have dis (x : s) (y) (e : P.Adj x.val y) (f : Q.Adj x.val y) : False :=
    diff x (Subtype.ext (((pm _).unique (pa x) e).trans ((qm _).unique f (qa x))))
  have separate (v w) : ¬(P.Adj v w ∧ Q.Adj v w) := by
    rintro ⟨e,f⟩
    rcases b.mem_of_adj (ps e) with ⟨h,_⟩|⟨_,h⟩
    · exact dis ⟨v,h⟩ _ e f
    · exact dis ⟨w,h⟩ _ e.symm f.symm
  have reg : (P ⊔ Q).IsRegularOfDegree 2 :=
    sup_matchings_isRegularOfDegree_two pm qm separate
  have conn := tf.2 _ (sup_le ps qs) (by convert reg)
  have eq : p '' A = q '' A := by
    have inc : p '' A ⊆ q '' A := by
      rintro _ ⟨x,h,rfl⟩
      exact ⟨_,closed x h,q.apply_symm_apply _⟩
    exact Set.eq_of_subset_of_ncard_le inc (by
      rw [Set.ncard_image_of_injective _ p.injective, Set.ncard_image_of_injective _ q.injective])
  let C := (Subtype.val '' A) ∪ (Subtype.val '' (p '' A))
  have edge {D : SimpleGraph (Fin n)} (m : ∀ v, ∃! w, D.Adj v w)
      (r : s ≃ t) (hr : ∀ x, D.Adj x.val (r x).val) (er : p '' A = r '' A)
      {v w} (hv : v ∈ C) (e : D.Adj v w) : w ∈ C := by
    unfold C at *
    rw [er] at hv ⊢
    rcases hv with ⟨x,h,rfl⟩|⟨_,⟨x,h,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨x,h,rfl⟩,(m _).unique (hr x) e⟩
    · exact Or.inl ⟨x,h,(m _).unique (hr x).symm e⟩
  have walk {v w} (l : (P ⊔ Q).Walk v w) (h : v ∈ C) : w ∈ C := by
    induction l with
    | nil => exact h
    | cons e _ ih =>
      apply ih
      rcases e with e|e
      · exact edge pm p pa rfl h e
      · exact edge qm q qa eq h e
  intro x
  obtain ⟨l⟩ := conn a.val x.val
  rcases walk l (Or.inl ⟨a,ha,rfl⟩) with ⟨y,h,e⟩|⟨y,_,e⟩
  · exact (show y = x from Subtype.ext e) ▸ h
  · exact (Set.disjoint_left.mp b.disjoint x.property (e ▸ y.property)).elim

lemma remove_pair (b : G.IsBipartiteWith s t)
    (reg : ∀ v, (G.neighborSet v).ncard = k)
    {p : s ≃ t} (hp : ∀ x, G.Adj x.val (p x).val) :
    ∃ D : SimpleGraph (Fin n), D ≤ G ∧ D.IsBipartiteWith s t ∧
      (∀ v, (D.neighborSet v).ncard = k - 1) ∧
      ∀ (x : s) (y : t), D.Adj x.val y.val ↔ G.Adj x.val y.val ∧ p x ≠ y := by
  let D := SimpleGraph.fromRel (fun i j => G.Adj i j ∧
    ∃ x : s, x.val = i ∧ (p x).val ≠ j)
  have sub : D ≤ G := by
    rintro i j ⟨_,⟨e,_⟩|⟨e,_⟩⟩
    · exact e
    · exact e.symm
  have adj (x : s) (y : t) : D.Adj x.val y.val ↔ G.Adj x.val y.val ∧ p x ≠ y := by
    refine ⟨fun e => ⟨sub e,?_⟩,fun h => ⟨h.1.ne,Or.inl ⟨h.1,x,rfl,fun he => h.2 (Subtype.ext he)⟩⟩⟩
    rcases e with ⟨_,⟨_,z,h,ne⟩|⟨_,z,h,_⟩⟩
    · rw [← show z = x from Subtype.ext h]
      exact fun he => ne (congrArg Subtype.val he)
    · exact (Set.disjoint_right.mp b.disjoint y.property (h ▸ z.property)).elim
  refine ⟨D,sub,⟨b.disjoint,fun _ _ h => b.mem_of_adj (sub h)⟩,?_,adj⟩
  intro v
  by_cases hk : k = 0
  · have := Set.ncard_le_ncard (show D.neighborSet v ⊆ G.neighborSet v from fun _ h => sub h)
    rw [reg] at this
    omega
  have cover : v ∈ s ∪ t := b.univ_eq_union_of_pos_degree (by omega) reg ▸ Set.mem_univ v
  rcases cover with h|h
  · let x : s := ⟨v,h⟩
    have ne : D.neighborSet v = G.neighborSet v \ {(p x).val} := by
      ext w
      by_cases hw : w ∈ t
      · exact (adj x ⟨w,hw⟩).trans (and_congr_right fun _ =>
          ⟨fun hh he => hh (Subtype.ext (Eq.symm he)),fun hh he => hh (congrArg Subtype.val he.symm)⟩)
      · have no : ¬ G.Adj v w := fun e => hw (isBipartiteWith_neighborSet_subset b h e)
        exact iff_of_false (fun e => no (sub e)) (fun e => no e.1)
    rw [ne,Set.ncard_sdiff_singleton_of_mem (show (p x).val ∈ G.neighborSet v from hp x),reg]
  · obtain ⟨y,hy⟩ := p.surjective ⟨v,h⟩
    have ev : (p y).val = v := congrArg Subtype.val hy
    subst v
    have ne : D.neighborSet (p y).val = G.neighborSet (p y).val \ {y.val} := by
      ext w
      by_cases hw : w ∈ s
      · rw [mem_neighborSet,adj_comm,adj ⟨w,hw⟩ (p y),p.injective.ne_iff]
        exact and_congr (G.adj_comm _ _) ⟨fun hh he => hh (Subtype.ext he),
          fun hh he => hh (congrArg Subtype.val he)⟩
      · have no : ¬ G.Adj (p y).val w := fun e => hw (isBipartiteWith_neighborSet_subset b.symm h e)
        exact iff_of_false (fun e => no (sub e)) (fun e => no e.1)
    rw [ne,Set.ncard_sdiff_singleton_of_mem (show y.val ∈ G.neighborSet (p y).val from (hp y).symm),reg]

lemma choose_pair (b : G.IsBipartiteWith s t)
    (reg : ∀ v, (G.neighborSet v).ncard = k) (pos : 1 ≤ k) :
    ∃ p : s ≃ t, ∀ x, G.Adj x.val (p x).val := by
  obtain ⟨M,hm⟩ := exists_perfectMatching_of_regular_bipartite b pos reg
  rw [Subgraph.isPerfectMatching_iff] at hm
  let f (x) := (hm x).choose
  have adj (x) : M.Adj x (f x) := (hm x).choose_spec.1
  have inv (x) : f (f x) = x := (hm _).unique (adj _) (adj x).symm
  exact ⟨{
    toFun := fun x => ⟨f x.val,isBipartiteWith_neighborSet_subset b x.property (M.adj_sub (adj _))⟩
    invFun := fun y => ⟨f y.val,isBipartiteWith_neighborSet_subset b.symm y.property (M.adj_sub (adj _))⟩
    left_inv := fun _ => Subtype.ext (inv _)
    right_inv := fun _ => Subtype.ext (inv _) },fun _ => M.adj_sub (adj _)⟩

lemma through_edge (b : G.IsBipartiteWith s t)
    (reg : ∀ v, (G.neighborSet v).ncard = k)
    (a : s) (c : t) (e : G.Adj a.val c.val) :
    ∃ p : s ≃ t, (∀ x, G.Adj x.val (p x).val) ∧ p a = c := by
  induction k generalizing G with
  | zero =>
    have h : 0 < (G.neighborSet a.val).ncard := by rw [Set.ncard_pos]; exact ⟨_,e⟩
    rw [reg] at h
    omega
  | succ k ih =>
    obtain ⟨p,hp⟩ := choose_pair b reg (by omega)
    by_cases h : p a = c
    · exact ⟨p,hp,h⟩
    obtain ⟨D,sub,bd,rd,ad⟩ := remove_pair b reg hp
    obtain ⟨q,hq,eq⟩ := ih bd rd ((ad a c).mpr ⟨e,h⟩)
    exact ⟨q,fun x => sub (hq x),eq⟩

/-- Of three disjoint perfect matchings at least one avoids both specified edges. -/
lemma alternative (b : G.IsBipartiteWith s t)
    (reg : ∀ v, (G.neighborSet v).ncard = k) (hk : 3 ≤ k)
    (a w : s) (c d : t) :
    ∃ q : s ≃ t, (∀ x, G.Adj x.val (q x).val) ∧ q a ≠ c ∧ q w ≠ d := by
  obtain ⟨p,hp⟩ := choose_pair b reg (by omega)
  obtain ⟨D,ds,bd,rd,ad⟩ := remove_pair b reg hp
  obtain ⟨q,hq⟩ := choose_pair bd rd (by omega)
  obtain ⟨L,ls,bl,rl,al⟩ := remove_pair bd rd hq
  obtain ⟨r,hr⟩ := choose_pair bl rl (by omega)
  have pq (x) := ((ad _ _).mp (hq x)).2
  have pr (x) := ((ad _ _).mp (ls (hr x))).2
  have qr (x) := ((al _ _).mp (hr x)).2
  by_cases h : p a ≠ c ∧ p w ≠ d
  · exact ⟨p,hp,h⟩
  by_cases g : q a ≠ c ∧ q w ≠ d
  · exact ⟨q,fun x => ds (hq x),g⟩
  refine ⟨r,fun x => ds (ls (hr x)),?_⟩
  have := pq a
  have := pq w
  have := pr a
  have := pr w
  have := qr a
  have := qr w
  grind

lemma positive (b : G.IsBipartiteWith s t) (all : s ∪ t = Set.univ)
    (tf : TwoFactorHamiltonian G) (odd : Fintype.card s % 2 = 1) {p q : s ≃ t}
    (hp : ∀ x, G.Adj x.val (p x).val) (hq : ∀ x, G.Adj x.val (q x).val)
    (diff : ∀ x, p x ≠ q x) :
    Equiv.Perm.sign (p.trans q.symm) = 1 := by
  let r : Equiv.Perm s := p.trans q.symm
  have move (x) : r x ≠ x := fun h => diff x (by simpa [r] using congrArg q h)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card s by omega)
  have cycle : r.IsCycle := by
    rw [Equiv.Perm.isCycle_iff_sameCycle (move a)]
    intro x
    refine ⟨fun _ => move x,fun _ => ?_⟩
    exact transitive_pair b all tf hp hq diff {y | r.SameCycle a y}
      (fun y hy => Equiv.Perm.SameCycle.trans hy (show r.SameCycle y (r y) from ⟨1,by simp⟩))
      a (Equiv.Perm.SameCycle.refl _ _) x
  have full : r.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, move x]
  change Equiv.Perm.sign r = _
  rw [Equiv.Perm.IsCycle.sign cycle, full, Finset.card_univ]
  rw [show Fintype.card s = 2 * (Fintype.card s / 2) + 1 by omega, pow_succ, pow_mul]
  simp

/-- Extend the first and last edges of the path c-a-d-w.
For a Hall obstruction let X be the rows left after removing a and w.
The images of X together with a under two matchings would coincide,
contradicting transitivity since w lies outside. -/
lemma two_edges (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = k)
    (pos : 1 ≤ k) (tf : TwoFactorHamiltonian G)
    (a w : s) (c d : t) (aw : a ≠ w) (cd : c ≠ d)
    (e : G.Adj a.val c.val) (f : G.Adj a.val d.val) (g : G.Adj w.val d.val) :
    ∃ r : s ≃ t, (∀ x, G.Adj x.val (r x).val) ∧ r a = c ∧ r w = d := by
  obtain ⟨p,hp,pc⟩ := through_edge b reg a c e
  obtain ⟨D,sub,bd,rd,ad⟩ := remove_pair b reg hp
  obtain ⟨q,hq,qd⟩ := through_edge bd rd a d ((ad a d).mpr ⟨f,by rw [pc]; exact cd⟩)
  have diff (x) := ((ad _ _).mp (hq x)).2
  let R (x : s) (y : t) := G.Adj x.val y.val ∧ (y = c → x = a) ∧ (y = d → x = w)
  have hall (U : Finset s) : U.card ≤ (Finset.univ.filter fun y => ∃ x ∈ U, R x y).card := by
    let V := Finset.univ.filter fun y => ∃ x ∈ U, R x y
    let X := (U.erase a).erase w
    let Y := insert d (insert c V)
    have inc (r : s ≃ t) (hr : ∀ x, G.Adj x.val (r x).val)
        (ra : r a ∈ ({c,d} : Finset t)) : (insert a X).image r ⊆ Y := by
      rintro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      by_cases sp : r x ∈ ({c,d} : Finset t)
      · simp only [Finset.mem_insert,Finset.mem_singleton] at sp
        simp only [Y,Finset.mem_insert]
        tauto
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at sp
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ra
        exact (sp.1 (ra.resolve_right sp.2)).elim
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        x,(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2,hr x,
        fun h => (sp.1 h).elim,fun h => (sp.2 h).elim⟩))
    have lift (A : Finset s) (B : Finset t) (x : s) (y : t) (h : x ∈ A → y ∈ B) :
        (insert y B).card + A.card ≤ B.card + (A.erase x).card + 1 := by
      by_cases hx : x ∈ A
      · rw [Finset.card_insert_of_mem (h hx),Finset.card_erase_of_mem hx]
        omega
      · rw [Finset.erase_eq_of_notMem hx]
        have := Finset.card_insert_le y B
        omega
    have hc := lift U V a c fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,a,h,e,fun _ => rfl,fun he => (cd he).elim⟩
    have hd := lift (U.erase a) (insert c V) w d fun h => Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,(Finset.mem_erase.mp h).2,g,
        fun he => (cd he.symm).elim,fun _ => rfl⟩)
    have bound : Y.card + U.card ≤ V.card + X.card + 2 := by
      dsimp only [Y,X]
      omega
    change U.card ≤ V.card
    by_contra! lt
    have ax : a ∉ X := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have full (r : s ≃ t) (hr : ∀ x, G.Adj x.val (r x).val)
        (ra : r a ∈ ({c,d} : Finset t)) : (insert a X).image r = Y := by
      refine Finset.eq_of_subset_of_card_le (inc r hr ra) ?_
      rw [Finset.card_image_of_injective _ r.injective,Finset.card_insert_of_notMem ax]
      omega
    have eq := (full p hp (by simp [pc])).trans
      (full q (fun x => sub (hq x)) (by simp [qd])).symm
    have closed (x) (hx : x ∈ insert a X) : q.symm (p x) ∈ insert a X := by
      have mem := Finset.mem_image_of_mem p hx
      rw [eq] at mem
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp mem
      rw [← h,q.symm_apply_apply]; exact hz
    have hw := transitive_pair b (b.univ_eq_union_of_pos_degree pos reg) tf hp
      (fun x => sub (hq x)) diff (↑(insert a X) : Set s) closed a (Finset.mem_insert_self _ _) w
    exact (Finset.mem_insert.mp hw).elim (Ne.symm aw) (Finset.notMem_erase _ _)
  obtain ⟨r,ir,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have br := (Fintype.bijective_iff_injective_and_card r).mpr ⟨ir,Fintype.card_congr p⟩
  refine ⟨Equiv.ofBijective r br,fun x => (hr x).1,?_,?_⟩
  · obtain ⟨x,hx⟩ := br.2 c
    exact (hr x).2.1 hx ▸ hx
  · obtain ⟨x,hx⟩ := br.2 d
    exact (hr x).2.2 hx ▸ hx

lemma no_rectangle (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = k)
    (hk : 4 ≤ k) (tf : TwoFactorHamiltonian G) (hn : n % 4 = 2)
    (a w : s) (c d : t) (aw : a ≠ w) (cd : c ≠ d)
    (ac : G.Adj a.val c.val) (ad : G.Adj a.val d.val)
    (wc : G.Adj w.val c.val) (wd : G.Adj w.val d.val) : False := by
  obtain ⟨p,hp,pc,pd⟩ := two_edges b reg (by omega) tf a w c d aw cd ac ad wd
  obtain ⟨D,sub,bd,rd,edges⟩ := remove_pair b reg hp
  obtain ⟨q,hq,qa,qw⟩ := alternative bd rd (by omega) a w d c
  have pq (x) := ((edges _ _).mp (hq x)).2
  let r := (Equiv.swap a w).trans p
  have ha : r a = d := by simp [r,pd]
  have hw : r w = c := by simp [r,pc]
  have other (x) (h : x ≠ a) (g : x ≠ w) : r x = p x := by
    simp [r,Equiv.swap_apply_of_ne_of_ne h g]
  have hr (x : s) : G.Adj x.val (r x).val := by
    by_cases h : x = a
    · rw [h,ha]; exact ad
    by_cases g : x = w
    · rw [g,hw]; exact wc
    rw [other x h g]; exact hp x
  have rq (x) : r x ≠ q x := by
    by_cases h : x = a
    · rw [h,ha]; exact qa.symm
    by_cases g : x = w
    · rw [g,hw]; exact qw.symm
    rw [other x h g]; exact pq x
  have all := b.univ_eq_union_of_pos_degree (by omega) reg
  have odd : Fintype.card s % 2 = 1 := by
    have := (b.card_eq_of_regular (by omega) reg).2
    rw [show Fintype.card s = s.toFinset.card by simp]
    omega
  have h := positive b all tf odd hp (fun x => sub (hq x)) pq
  have g := positive b all tf odd hr (fun x => sub (hq x)) rq
  change Equiv.Perm.sign ((p.trans q.symm : Equiv.Perm s) * Equiv.swap a w) = 1 at g
  rw [map_mul,h,Equiv.Perm.sign_swap aw,one_mul] at g
  exact (by decide : (-1 : ℤˣ) ≠ 1) g

lemma no_square (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = k)
    (hk : 4 ≤ k) (tf : TwoFactorHamiltonian G) (hn : n % 4 = 2)
    (x y) (xy : x ≠ y) : (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1 := by
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  rintro u ⟨xu,yu⟩ v ⟨xv,yv⟩
  by_contra uv
  have bad {l r : Set (Fin n)} (h : G.IsBipartiteWith l r) (hx : x ∈ l) : False := by
    have hu := isBipartiteWith_neighborSet_subset h hx xu
    have hv := isBipartiteWith_neighborSet_subset h hx xv
    have hy := isBipartiteWith_neighborSet_subset h.symm hu (Adj.symm yu)
    exact no_rectangle h reg hk tf hn ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨v,hv⟩
      (fun he => xy (congrArg Subtype.val he)) (fun he => uv (congrArg Subtype.val he))
      xu xv yu yv
  rcases b.mem_of_adj xu with ⟨hx,_⟩ | ⟨hx,_⟩
  · exact bad b hx
  · exact bad b.symm hx

lemma degree_fin (reg : ∀ x, (G.neighborSet x).ncard = 4) (x : Fin n) :
    (G.neighborFinset x).card = 4 := by
  rw [← Set.ncard_coe_finset, G.coe_neighborFinset, reg]

lemma ring_size (reg : ∀ x, (G.neighborSet x).ncard = 4)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (v) :
    ((G.neighborFinset v).biUnion fun x => (G.neighborFinset x).erase v).card = 12 := by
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
  have eq (x) (hx : x ∈ G.neighborFinset v) : (f x).card = 3 := by
    unfold f
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hx).symm),degree_fin reg]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,degree_fin reg]
  rfl

lemma lower (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = 4)
    (tf : TwoFactorHamiltonian G) (hn : n % 4 = 2) : 26 ≤ n := by
  have bal := (b.card_eq_of_regular (by decide : 1 ≤ 4) reg).2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  have sq := no_square b reg (by decide) tf hn
  let f := fun x => (G.neighborFinset x).erase v
  have size : ((G.neighborFinset v).biUnion f).card = 12 := ring_size reg sq v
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
  omega

/-- Peel off perfect matchings down to any positive degree. -/
lemma reduce_degree (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = k)
    (d : ℕ) (pos : 1 ≤ d) (le : d ≤ k) :
    ∃ D : SimpleGraph (Fin n), D ≤ G ∧ (∀ v, (D.neighborSet v).ncard = d) := by
  induction k generalizing G with
  | zero => omega
  | succ k ih =>
    by_cases h : d = k + 1
    · exact ⟨G,le_rfl,fun x => (reg x).trans h.symm⟩
    obtain ⟨p,hp⟩ := choose_pair b reg (by omega)
    obtain ⟨D,sub,bd,rd,_⟩ := remove_pair b reg hp
    obtain ⟨L,sl,rl⟩ := ih bd rd (by omega)
    exact ⟨L,sl.trans sub,rl⟩

lemma inherit_factor (b : G.IsBipartiteWith s t) (tf : TwoFactorHamiltonian G)
    {D : SimpleGraph (Fin n)} (sub : D ≤ G) (reg : ∀ v, (D.neighborSet v).ncard = k)
    (le : 2 ≤ k) : TwoFactorHamiltonian D := by
  have bd : D.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ h => b.mem_of_adj (sub h)⟩
  obtain ⟨F,fs,fr⟩ := reduce_degree bd reg 2 (by decide) le
  refine ⟨⟨F,fs,?_⟩,fun L h r => tf.2 _ (h.trans sub) r⟩
  have deg : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact fr x
  convert deg

/-- Relative signs in the cubic graph factor through the omitted matching. -/
lemma signs (b : G.IsBipartiteWith s t) (reg : ∀ v, (G.neighborSet v).ncard = 4)
    (tf : TwoFactorHamiltonian G) (hn : n % 4 = 2)
    {D : SimpleGraph (Fin n)} (sub : D ≤ G) {p : s ≃ t}
    (hp : ∀ x, G.Adj x.val (p x).val) (avoid : ∀ x, ¬ D.Adj x.val (p x).val)
    (r q : s ≃ t) (hr : ∀ x, D.Adj x.val (r x).val)
    (hq : ∀ x, D.Adj x.val (q x).val) : Equiv.Perm.sign (r.trans q.symm) = 1 := by
  have all := b.univ_eq_union_of_pos_degree (by decide : 1 ≤ 4) reg
  have odd : Fintype.card s % 2 = 1 := by
    have := (b.card_eq_of_regular (by decide : 1 ≤ 4) reg).2
    rw [show Fintype.card s = s.toFinset.card by simp]
    omega
  have h := positive b all tf odd (fun x => sub (hr x)) hp
    (fun x e => avoid x (by rw [← e]; exact hr x))
  have g := positive b all tf odd hp (fun x => sub (hq x))
    (fun x e => avoid x (by rw [e]; exact hq x))
  have eq : (r.trans q.symm : Equiv.Perm s) =
      (p.trans q.symm : Equiv.Perm s) * (r.trans p.symm : Equiv.Perm s) := by
    ext x
    simp
  rw [eq,map_mul,h,g,one_mul]
end HighDegree

namespace OMA.R_arxiv_2504_12095_R1_H2_R1_H1_R1
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical

/-- The required case of the cubic det-extremal classification.
The final quantifier expresses membership in the smallest class
containing Heawood and closed under isomorphism and star product. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (s t : Set (Fin n)),
    26 ≤ n → n % 4 = 2 → D.IsBipartiteWith s t →
    (∀ v, (D.neighborSet v).ncard = 3) → TwoFactorHamiltonian D →
    (∀ r q : s ≃ t, (∀ x, D.Adj x.val (r x).val) →
      (∀ x, D.Adj x.val (q x).val) → Equiv.Perm.sign (r.trans q.symm) = 1) →
    ∀ C : (V : Type) → SimpleGraph V → Prop,
      C _ heawood →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W),
        C V A → (A ≃g B) → C W B) →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W)
        (x : V) (y : W) (e : A.neighborSet x ≃ B.neighborSet y),
        C V A → C W B → C _ (starProduct A B x y e)) →
      C _ D

/-- Single-edge maximality for the Heawood star products. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (s t : Set (Fin n)),
    26 ≤ n → n % 4 = 2 → D.IsBipartiteWith s t →
    (∀ v, (D.neighborSet v).ncard = 3) → TwoFactorHamiltonian D →
    (∀ C : (V : Type) → SimpleGraph V → Prop,
      C _ heawood →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W),
        C V A → (A ≃g B) → C W B) →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W)
        (x : V) (y : W) (e : A.neighborSet x ≃ B.neighborSet y),
        C V A → C W B → C _ (starProduct A B x y e)) →
      C _ D) →
    ∀ (a : s) (c : t), ¬ D.Adj a.val c.val →
    ∃ F : SimpleGraph (Fin n),
      (∀ x y, F.Adj x y → D.Adj x y ∨
        (x = a.val ∧ y = c.val) ∨ (x = c.val ∧ y = a.val)) ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Connected

theorem main : H1 → H2 → OMA.R_arxiv_2504_12095_R1_H2_R1.H1 := by
  classical
  intro classify maximal n k K hn hk bip reg tf
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  obtain ⟨G,sub,rg⟩ := reduce_degree b reg 4 (by decide) hk
  have bg : G.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ e => b.mem_of_adj (sub e)⟩
  have tg := inherit_factor b tf sub rg (by decide)
  have size := lower bg rg tg hn
  obtain ⟨p,hp⟩ := choose_pair bg rg (by decide)
  obtain ⟨D,ds,bd,rd,edges⟩ := remove_pair bg rg hp
  have td := inherit_factor bg tg ds rd (by decide)
  have avoid (x : s) : ¬ D.Adj x.val (p x).val := fun e => ((edges _ _).mp e).2 rfl
  have built := classify n D s t size hn bd rd td (signs bg rg tg hn ds hp avoid)
  have bal := (bg.card_eq_of_regular (by decide : 1 ≤ 4) rg).2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  let a : s := ⟨v, Set.mem_toFinset.mp hv⟩
  obtain ⟨F,hF,rf,disc⟩ := maximal n D s t size hn bd rd td built a (p a) (avoid a)
  have fs : F ≤ G := by
    intro x y e
    rcases hF x y e with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ds h
    · exact hp a
    · exact (hp a).symm
  have fr : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact rf x
  exact disc (tg.2 F fs (by convert fr))
end OMA.R_arxiv_2504_12095_R1_H2_R1_H1_R1
