import QICLean.Algebra.Module.GeneralizedEigenproduct
import QICLean.Kraus.Wielandt.ExactLength.Bridge
import QICLean.Kraus.Wielandt.ExactLength.Commutant
import QICLean.Kraus.Wielandt.ExactLength.Commutator
import QICLean.Kraus.Wielandt.ExactLength.Commuting
import QICLean.Kraus.Wielandt.ExactLength.Compression
import QICLean.Kraus.Wielandt.ExactLength.Conjugation
import QICLean.Kraus.Wielandt.ExactLength.EarlySymmetry
import QICLean.Kraus.Wielandt.ExactLength.Generic
import QICLean.Kraus.Wielandt.ExactLength.InvariantProduct
import QICLean.Kraus.Wielandt.ExactLength.ProjectivePowers
import QICLean.Kraus.Wielandt.ExactLength.SpectralWeights
import QICLean.Kraus.Wielandt.ExactLength.TraceTest

#print axioms Module.End.mem_maxGenEigenspace_of_bilinear
#print axioms Wielandt.exists_short_mul_ne_zero
#print axioms Wielandt.exists_mul_ne_zero_of_commute
#print axioms Wielandt.scalar_or_scalar_of_conjInvariant
#print axioms Wielandt.scalar_of_commute_of_conjInvariant
#print axioms Wielandt.finrank_inter_add_le_sylvester
#print axioms Wielandt.eq_smul_pow_of_trace_zero
#print axioms Wielandt.finrank_pow_eq_succ_of_trace_zero
#print axioms Wielandt.exists_compressed_word
#print axioms Wielandt.ConjInvariant
#print axioms Wielandt.conjInvariant_iff
#print axioms Wielandt.ConjInvariant.mul
#print axioms Wielandt.ConjInvariant.inv
#print axioms Wielandt.conjInvariant_of_mem
#print axioms Wielandt.exists_conjugation_avoiding
#print axioms Wielandt.pow_eq_top_of_opposite_compression
#print axioms Wielandt.eventually_isUnit_add_smul
#print axioms Wielandt.eventually_notMem_map_mulRight
#print axioms Wielandt.exists_moving_letter
#print axioms Wielandt.commutator_mem_of_pencil
#print axioms Wielandt.mul_ne_zero_of_conjInvariant
#print axioms Wielandt.exists_opposite_compression
#print axioms Wielandt.exists_conjugation_weight
#print axioms Wielandt.traceAnnihilator
#print axioms Wielandt.mem_traceAnnihilator
#print axioms Wielandt.finrank_add_traceAnnihilator
#print axioms Wielandt.eq_zero_of_traceAnnihilator_range_le
#print axioms Wielandt.eq_zero_of_traceAnnihilator_le_ker
#print axioms Wielandt.mul_mem_traceAnnihilator
#print axioms Wielandt.conj_mem_traceAnnihilator
