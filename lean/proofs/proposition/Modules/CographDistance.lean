import Target
import CographDistanceAlgebra
import D5.S3.Combinatorics.Graph.Cographs.CographSeinsche

namespace MannaMandalTuraDistanceIntegrality

open Matrix Polynomial

instance Cotree.vertexFintype : (T : Cotree) → Fintype T.Vertex
  | .leaf => inferInstanceAs (Fintype Unit)
  | .union l r =>
    letI := vertexFintype l
    letI := vertexFintype r
    inferInstanceAs (Fintype (l.Vertex ⊕ r.Vertex))
  | .join l r =>
    letI := vertexFintype l
    letI := vertexFintype r
    inferInstanceAs (Fintype (l.Vertex ⊕ r.Vertex))

instance Cotree.vertexDecidableEq : (T : Cotree) → DecidableEq T.Vertex
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .union l r =>
    letI := vertexDecidableEq l
    letI := vertexDecidableEq r
    inferInstanceAs (DecidableEq (l.Vertex ⊕ r.Vertex))
  | .join l r =>
    letI := vertexDecidableEq l
    letI := vertexDecidableEq r
    inferInstanceAs (DecidableEq (l.Vertex ⊕ r.Vertex))

instance Cotree.vertexNonempty : (T : Cotree) → Nonempty T.Vertex
  | .leaf => inferInstanceAs (Nonempty Unit)
  | .union l r =>
    letI := vertexNonempty l
    inferInstanceAs (Nonempty (l.Vertex ⊕ r.Vertex))
  | .join l r =>
    letI := vertexNonempty l
    inferInstanceAs (Nonempty (l.Vertex ⊕ r.Vertex))

theorem Cotree.vertex_card (T : Cotree) : Fintype.card T.Vertex = T.leafCount := by
  induction T with
  | leaf => decide
  | union l r hl hr =>
    change Fintype.card (l.Vertex ⊕ r.Vertex) = l.leafCount + r.leafCount
    rw [Fintype.card_sum, hl, hr]
  | join l r hl hr =>
    change Fintype.card (l.Vertex ⊕ r.Vertex) = l.leafCount + r.leafCount
    rw [Fintype.card_sum, hl, hr]

noncomputable def Cotree.localMatrix : (T : Cotree) → Matrix T.Vertex T.Vertex ℤ
  | .leaf => 0
  | .union l r => Cograph.block l.localMatrix r.localMatrix 2
  | .join l r => Cograph.block l.localMatrix r.localMatrix 1

theorem Cograph.shift_zero {V : Type} (A : Matrix V V ℤ) : Cograph.shift A 0 = A := by
  ext i j
  simp [Cograph.shift]

theorem Cotree.union_polynomials (l r : Cotree) :
    (l.union r).polynomials =
      (l.polynomials.1 * r.polynomials.1 - C (2 : ℤ) ^ 2 * l.polynomials.2 * r.polynomials.2,
        l.polynomials.2 * r.polynomials.1 + l.polynomials.1 * r.polynomials.2 +
          2 * C (2 : ℤ) * l.polynomials.2 * r.polynomials.2) := rfl

theorem Cotree.join_polynomials (l r : Cotree) :
    (l.join r).polynomials =
      (l.polynomials.1 * r.polynomials.1 - C (1 : ℤ) ^ 2 * l.polynomials.2 * r.polynomials.2,
        l.polynomials.2 * r.polynomials.1 + l.polynomials.1 * r.polynomials.2 +
          2 * C (1 : ℤ) * l.polynomials.2 * r.polynomials.2) := rfl

theorem Cotree.characteristic_pair (T : Cotree) :
    T.polynomials.1 = T.localMatrix.charpoly ∧
    T.polynomials.2 = T.localMatrix.charpoly - (Cograph.shift T.localMatrix 1).charpoly := by
  induction T with
  | leaf =>
    change (X : ℤ[X]) = (0 : Matrix Unit Unit ℤ).charpoly ∧
      (1 : ℤ[X]) = (0 : Matrix Unit Unit ℤ).charpoly -
        (Cograph.shift (0 : Matrix Unit Unit ℤ) 1).charpoly
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charpoly, Matrix.det_unique]
    simp [Cograph.shift, Matrix.charmatrix_apply_eq]
  | union l r il ir =>
    simp only [Cotree.union_polynomials, Cotree.localMatrix]
    rw [il.1, il.2, ir.1, ir.2]
    have hz := Cograph.block_charpoly l.localMatrix r.localMatrix 2 0
    have ho := Cograph.block_charpoly l.localMatrix r.localMatrix 2 1
    simp only [Cograph.shift_zero, C_0, C_1, zero_mul, sub_zero, one_mul] at hz ho
    change _ = (Cograph.block l.localMatrix r.localMatrix 2).charpoly ∧ _ =
      (Cograph.block l.localMatrix r.localMatrix 2).charpoly -
        (Cograph.shift (Cograph.block l.localMatrix r.localMatrix 2) 1).charpoly
    rw [hz, ho, sub_sub_cancel]
    exact ⟨rfl, rfl⟩
  | join l r il ir =>
    simp only [Cotree.join_polynomials, Cotree.localMatrix]
    rw [il.1, il.2, ir.1, ir.2]
    have hz := Cograph.block_charpoly l.localMatrix r.localMatrix 1 0
    have ho := Cograph.block_charpoly l.localMatrix r.localMatrix 1 1
    simp only [Cograph.shift_zero, C_0, C_1, zero_mul, sub_zero, one_mul] at hz ho
    change _ = (Cograph.block l.localMatrix r.localMatrix 1).charpoly ∧ _ =
      (Cograph.block l.localMatrix r.localMatrix 1).charpoly -
        (Cograph.shift (Cograph.block l.localMatrix r.localMatrix 1) 1).charpoly
    rw [hz, ho, sub_sub_cancel]
    simp



end MannaMandalTuraDistanceIntegrality

namespace MannaMandalTuraDistanceIntegrality

open Matrix SimpleGraph Classical

theorem Cotree.join_adj_inl {l r : Cotree} (i j : l.Vertex) :
    (l.join r).graph.Adj (.inl i) (.inl j) ↔ l.graph.Adj i j := by
  change ((l.graphᶜ).sum (r.graphᶜ))ᶜ.Adj (.inl i) (.inl j) ↔ _
  rw [SimpleGraph.compl_adj, sum_adj_inl, SimpleGraph.compl_adj]
  by_cases heq : i = j
  · subst j
    simp
  · simp [heq]

theorem Cotree.join_adj_inr {l r : Cotree} (i j : r.Vertex) :
    (l.join r).graph.Adj (.inr i) (.inr j) ↔ r.graph.Adj i j := by
  change ((l.graphᶜ).sum (r.graphᶜ))ᶜ.Adj (.inr i) (.inr j) ↔ _
  rw [SimpleGraph.compl_adj, sum_adj_inr, SimpleGraph.compl_adj]
  by_cases heq : i = j
  · subst j
    simp
  · simp [heq]

theorem Cotree.join_adj_cross {l r : Cotree} (i : l.Vertex) (j : r.Vertex) :
    (l.join r).graph.Adj (.inl i) (.inr j) := by
  change ((l.graphᶜ).sum (r.graphᶜ))ᶜ.Adj (.inl i) (.inr j)
  rw [SimpleGraph.compl_adj]
  simp

theorem Cotree.matrix_by_adjacency (T : Cotree) (i j : T.Vertex) :
    T.localMatrix i j = if i = j then 0 else if T.graph.Adj i j then 1 else 2 := by
  induction T with
  | leaf =>
    have heq : i = j := @Subsingleton.elim Unit _ i j
    simp [Cotree.localMatrix, heq]
  | union l r il ir =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Cotree.localMatrix, Cograph.block, Cotree.graph, il, ir]
    · by_cases h : i = j
      · subst j
        simp
        rfl
      · have h' : (Sum.inl i : l.Vertex ⊕ r.Vertex) ≠ .inl j := fun e => h (Sum.inl.inj e)
        simp only [h, ite_false]
        symm
        split
        · rename_i he
          exact False.elim (h' he)
        · rfl
    · by_cases h : i = j
      · subst j
        simp
        rfl
      · have h' : (Sum.inr i : l.Vertex ⊕ r.Vertex) ≠ .inr j := fun e => h (Sum.inr.inj e)
        simp only [h, ite_false]
        symm
        split
        · rename_i he
          exact False.elim (h' he)
        · rfl
  | join l r il ir =>
    rcases i with i | i <;> rcases j with j | j
    · simp [Cotree.localMatrix, Cograph.block, il, Cotree.join_adj_inl]
      by_cases h : i = j
      · subst j
        simp
        rfl
      · have h' : (Sum.inl i : l.Vertex ⊕ r.Vertex) ≠ .inl j := fun e => h (Sum.inl.inj e)
        simp only [h, ite_false]
        symm
        split
        · rename_i he
          exact False.elim (h' he)
        · rfl
    · simp [Cotree.localMatrix, Cograph.block, Cotree.join_adj_cross]
    · simp [Cotree.localMatrix, Cograph.block, (Cotree.join_adj_cross j i (l := l) (r := r)).symm]
    · simp [Cotree.localMatrix, Cograph.block, ir, Cotree.join_adj_inr]
      by_cases h : i = j
      · subst j
        simp
        rfl
      · have h' : (Sum.inr i : l.Vertex ⊕ r.Vertex) ≠ .inr j := fun e => h (Sum.inr.inj e)
        simp only [h, ite_false]
        symm
        split
        · rename_i he
          exact False.elim (h' he)
        · rfl

theorem Cotree.common_neighbor (T : Cotree) (hT : T.HasConnectedRoot) {i j : T.Vertex}
    (hne : i ≠ j) (hn : ¬T.graph.Adj i j) : (T.graph.commonNeighbors i j).Nonempty := by
  cases T with
  | leaf => exact False.elim (hne (@Subsingleton.elim Unit _ i j))
  | union l r => exact False.elim hT
  | join l r =>
    rcases i with i | i <;> rcases j with j | j
    · obtain ⟨v⟩ := r.vertexNonempty
      exact ⟨Sum.inr v, Cotree.join_adj_cross i v, Cotree.join_adj_cross j v⟩
    · exact False.elim (hn (Cotree.join_adj_cross i j))
    · exact False.elim (hn (Cotree.join_adj_cross j i).symm)
    · obtain ⟨v⟩ := l.vertexNonempty
      exact ⟨Sum.inl v, (Cotree.join_adj_cross v i).symm, (Cotree.join_adj_cross v j).symm⟩

theorem Cotree.matrix_by_distance {V : Type} {G : SimpleGraph V}
    (T : Cotree) (hT : T.HasConnectedRoot) (e : T.graph ≃g G) (i j : T.Vertex) :
    (T.localMatrix i j : ℝ) = distanceMatrix G (e i) (e j) := by
  rw [T.matrix_by_adjacency i j]
  by_cases heq : i = j
  · subst j
    simp [distanceMatrix]
  · have heq' : e i ≠ e j := fun h => heq (e.injective h)
    by_cases ha : T.graph.Adj i j
    · have hadj : G.Adj (e i) (e j) := e.map_rel_iff.mpr ha
      simp [heq, ha, distanceMatrix, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · have hna : ¬G.Adj (e i) (e j) := fun h => ha (e.map_rel_iff.mp h)
      obtain ⟨v, hv⟩ := T.common_neighbor hT heq ha
      have hv' : e v ∈ G.commonNeighbors (e i) (e j) := by
        exact ⟨e.map_rel_iff.mpr hv.1, e.map_rel_iff.mpr hv.2⟩
      have hd : G.edist (e i) (e j) = 2 :=
        SimpleGraph.edist_eq_two_iff.mpr ⟨heq', hna, ⟨e v, hv'⟩⟩
      simp [heq, ha, distanceMatrix, SimpleGraph.dist, hd]



end MannaMandalTuraDistanceIntegrality

namespace MannaMandalTuraDistanceIntegrality

open Matrix Polynomial

theorem Cotree.polynomial_is_distance_charpoly {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (T : Cotree) (hT : T.HasConnectedRoot) (e : T.graph ≃g G) :
    T.polynomials.1.map (Int.castRingHom ℝ) = (distanceMatrix G).charpoly := by
  rw [(T.characteristic_pair).1, ← Matrix.charpoly_map, ← Matrix.charpoly_reindex e.toEquiv]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  have he := T.matrix_by_distance hT e (e.toEquiv.symm i) (e.toEquiv.symm j)
  change (T.localMatrix (e.toEquiv.symm i) (e.toEquiv.symm j) : ℝ) =
    distanceMatrix G (e.toEquiv (e.toEquiv.symm i)) (e.toEquiv (e.toEquiv.symm j)) at he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  exact he

theorem Cotree.criterion_iff {V : Type} [Fintype V] {G : SimpleGraph V}
    (T : Cotree) (hT : T.HasConnectedRoot) (e : T.graph ≃g G) :
    DistanceIntegral G ↔ T.SatisfiesCriterion := by
  classical
  have hA : (distanceMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    change (G.dist j i : ℝ) = (G.dist i j : ℝ)
    rw [SimpleGraph.dist_comm]
  have hdiag (i : V) : distanceMatrix G i i = 0 := by simp [distanceMatrix]
  have hentries (i j : V) : |distanceMatrix G i j| ≤ 2 := by
    have he := T.matrix_by_distance hT e (e.toEquiv.symm i) (e.toEquiv.symm j)
    change (T.localMatrix (e.toEquiv.symm i) (e.toEquiv.symm j) : ℝ) =
      distanceMatrix G (e.toEquiv (e.toEquiv.symm i)) (e.toEquiv (e.toEquiv.symm j)) at he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    rw [← he, T.matrix_by_adjacency]
    split <;> (try split) <;> norm_num
  have hcard : Fintype.card V = T.leafCount :=
    (Fintype.card_congr e.toEquiv).symm.trans T.vertex_card
  have hcrit := distance_certificate_iff hA hdiag hentries (T.polynomial_is_distance_charpoly hT e)
  rw [hcard] at hcrit
  unfold distanceRootProduct at hcrit
  rw [← Finset.prod_pow] at hcrit
  unfold Cotree.SatisfiesCriterion Cotree.integerRootPolynomial
  rw [← hcrit]
  constructor
  · intro h x
    rintro ⟨v, hv, he⟩
    exact h x (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩)
  · intro h x hx
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hx
    exact h x ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩



end MannaMandalTuraDistanceIntegrality

namespace MannaMandalTuraDistanceIntegrality

theorem component_split {V : Type} [DecidableEq V] (s : Finset V)
    (H : SimpleGraph (↑s : Type)) (h : ¬H.Preconnected) :
    ∃ l r : Finset V,
      l.Nonempty ∧ r.Nonempty ∧ l ∪ r = s ∧ Disjoint l r ∧
      ∀ (u : ↑s) (v : ↑s), u.val ∈ l → v.val ∈ r → ¬H.Adj u v := by
  classical
  simp only [SimpleGraph.Preconnected, not_forall] at h
  obtain ⟨u, v, huv⟩ := h
  let l := s.filter fun x => ∃ hx : x ∈ s, H.Reachable u ⟨x, hx⟩
  let r := s \ l
  have hl : l ⊆ s := Finset.filter_subset _ _
  have hl_mem (x : ↑s) : x.val ∈ l ↔ H.Reachable u x := by
    rcases x with ⟨x, hx⟩
    simp [l, hx]
  have hr_mem (x : ↑s) : x.val ∈ r ↔ ¬H.Reachable u x := by
    simp [r, x.property, hl_mem]
  refine ⟨l, r, ⟨u, (hl_mem u).mpr .rfl⟩, ⟨v, (hr_mem v).mpr huv⟩, ?_, ?_, ?_⟩
  · exact Finset.union_sdiff_of_subset hl
  · exact Finset.disjoint_sdiff
  · intro x y hx hy hxy
    exact (hr_mem y).mp hy (((hl_mem x).mp hx).trans hxy.reachable)

theorem cotree_partition {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hp : G.IsP4Free) (s : Finset V) (hs : 1 < s.card) :
    ∃ (l r : Finset V) (join : Bool),
      l.Nonempty ∧ r.Nonempty ∧ l ∪ r = s ∧ Disjoint l r ∧
      ∀ u ∈ l, ∀ v ∈ r, G.Adj u v ↔ join = true := by
  classical
  have : Nontrivial (↑s : Type) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simpa only [Fintype.card_coe] using hs)
  let H := G.induce (s : Set V)
  have hpH : H.IsP4Free := hp.induce _
  rcases hpH.not_preconnected_or_compl with hl | hr
  · obtain ⟨l,r,hln,hrn,hu,hd,hcross⟩ := component_split s H hl
    refine ⟨l,r,false,hln,hrn,hu,hd,?_⟩
    intro u hu' v hv'
    have hu'' : u ∈ s := hu ▸ Finset.mem_union_left r hu'
    have hv'' : v ∈ s := hu ▸ Finset.mem_union_right l hv'
    simpa [H, SimpleGraph.induce_adj] using hcross ⟨u, hu''⟩ ⟨v, hv''⟩ hu' hv'
  · obtain ⟨l,r,hln,hrn,hu,hd,hcross⟩ := component_split s Hᶜ hr
    refine ⟨l,r,true,hln,hrn,hu,hd,?_⟩
    intro u hu' v hv'
    have hu'' : u ∈ s := hu ▸ Finset.mem_union_left r hu'
    have hv'' : v ∈ s := hu ▸ Finset.mem_union_right l hv'
    have hne : (⟨u, hu''⟩ : ↑s) ≠ ⟨v, hv''⟩ := by
      intro h
      have he : u = v := congrArg Subtype.val h
      exact Finset.disjoint_left.mp hd hu' (he.symm ▸ hv')
    have hn := hcross ⟨u, hu''⟩ ⟨v, hv''⟩ hu' hv'
    rw [H.compl_adj] at hn
    simpa [H, SimpleGraph.induce_adj, hne] using hn

end MannaMandalTuraDistanceIntegrality

namespace MannaMandalTuraDistanceIntegrality

open SimpleGraph

theorem assemble_cotree_iso {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (l r : Finset V) (L R : Cotree) (join : Bool)
    (eL : L.graph ≃g G.induce (l : Set V)) (eR : R.graph ≃g G.induce (r : Set V))
    (hd : Disjoint l r) (hcross : ∀ u ∈ l, ∀ v ∈ r, G.Adj u v ↔ join = true) :
    Nonempty ((if join then L.join R else L.union R).graph ≃g G.induce ((l ∪ r : Finset V) : Set V)) := by
  let e := (eL.toEquiv.sumCongr eR.toEquiv).trans (Equiv.Finset.union l r hd)
  cases join
  · refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact eL.map_rel_iff
    · exact iff_of_false (fun h => Bool.false_ne_true ((hcross _ (eL i).property _ (eR j).property).mp h))
        (by change ¬(L.graph.sum R.graph).Adj (.inl i) (.inr j); simp)
    · exact iff_of_false (fun h => Bool.false_ne_true
          ((hcross _ (eL j).property _ (eR i).property).mp ((G.adj_comm _ _).mp h)))
        (by change ¬(L.graph.sum R.graph).Adj (.inr i) (.inl j); simp)
    · exact eR.map_rel_iff
  · refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact eL.map_rel_iff.trans (Cotree.join_adj_inl i j).symm
    · exact iff_of_true ((hcross _ (eL i).property _ (eR j).property).mpr rfl)
        (Cotree.join_adj_cross i j)
    · exact iff_of_true ((G.adj_comm _ _).mp ((hcross _ (eL j).property _ (eR i).property).mpr rfl))
        (Cotree.join_adj_cross j i).symm
    · exact eR.map_rel_iff.trans (Cotree.join_adj_inr i j).symm

theorem cotree_induced {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hp : G.IsP4Free) (s : Finset V) (hs : s.Nonempty) :
    ∃ T : Cotree, Nonempty (T.graph ≃g G.induce (s : Set V)) := by
  classical
  by_cases hcard : 1 < s.card
  · obtain ⟨l, r, join, hl, hr, hs', hd, hcross⟩ := cotree_partition G hp s hcard
    have hlt : l.card < s.card := by
      rw [← hs', Finset.card_union_of_disjoint hd]
      exact Nat.lt_add_of_pos_right hr.card_pos
    have hrt : r.card < s.card := by
      rw [← hs', Finset.card_union_of_disjoint hd]
      exact Nat.lt_add_of_pos_left hl.card_pos
    obtain ⟨L, ⟨eL⟩⟩ := cotree_induced hp l hl
    obtain ⟨R, ⟨eR⟩⟩ := cotree_induced hp r hr
    exact ⟨_, hs' ▸ assemble_cotree_iso G l r L R join eL eR hd hcross⟩
  · have h : s.card = 1 := by
      have := hs.card_pos
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    let e : Unit ≃ (↑({v} : Finset V) : Type) :=
      ⟨fun _ => ⟨v, Finset.mem_singleton_self v⟩, fun _ => (), fun _ => rfl,
        fun u => Subtype.ext (Finset.mem_singleton.mp u.property).symm⟩
    refine ⟨Cotree.leaf, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
    intro i j
    change G.Adj v v ↔ False
    simp
termination_by s.card

theorem cotree_for_connected_graph {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsEmpty (SimpleGraph.pathGraph 4 ↪g G)) :
    ∃ T : Cotree, T.HasConnectedRoot ∧ Nonempty (T.graph ≃g G) := by
  classical
  have hp' : G.IsP4Free :=
    SimpleGraph.isP4Free_iff_not_pathGraph_four_isIndContained.mpr (fun h => hp.false h.some)
  have : Nonempty V := hc.nonempty
  obtain ⟨T, ⟨eT⟩⟩ := cotree_induced hp' (Finset.univ : Finset V) Finset.univ_nonempty
  have eu : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]
    exact G.induceUnivIso
  have e : T.graph ≃g G := eT.trans eu
  have ht : T.graph.Connected := e.connected_iff.mpr hc
  refine ⟨T, ?_, ⟨e⟩⟩
  cases T with
  | leaf => trivial
  | union l r => exact False.elim (not_connected_sum (G := l.graph) (H := r.graph) ht)
  | join l r => trivial

end MannaMandalTuraDistanceIntegrality
