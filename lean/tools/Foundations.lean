import GP

/-! Read-only checks on the upstream signatures used by the statement. -/
#print propext
#print Classical.choice
#print Quot.sound
#print SimpleGraph.IsTree
#print SimpleGraph.IsAcyclic
#print SimpleGraph.Connected
#print SimpleGraph.Reachable
#print SimpleGraph.edgeSet
#print SimpleGraph.edgeFinset
#print Sym2.lift
#print IsLeast
#print BddBelow
#print EuclideanSpace
#check @EuclideanSpace.dist_eq
#check @Real.sqrt_nonneg
#check @Real.sq_sqrt
#print axioms Real.sq_sqrt
#print axioms GP.plane_distance
#print axioms GP.Standard.lengths_eq
#print axioms GP.Standard.M_isLeast
#print axioms GP.candidates_nonempty
#print axioms GP.candidates_bddBelow
#print axioms GP.S_eq_geometric_inf
#print axioms GP.geometric_contact
#print axioms GP135.Tree.section5_boundary
#print axioms GP.network
#print axioms GP.finite_superset
#print axioms GP.gilbert_pollak
#print axioms GP.gilbert_pollak_standard
#print axioms GP.gilbert_pollak_library
