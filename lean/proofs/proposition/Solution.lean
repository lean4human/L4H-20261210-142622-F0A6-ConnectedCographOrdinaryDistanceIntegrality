-- trureturing-ref: ac9e436eccdb4b05cfa513edbd046ccba65a282e
import Target
import CographDistance

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ G hc hp
  refine ⟨MannaMandalTuraDistanceIntegrality.cotree_for_connected_graph G hc hp, ?_⟩
  rintro T hT ⟨e⟩
  exact T.criterion_iff hT e
