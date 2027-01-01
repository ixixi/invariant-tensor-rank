module

import InvariantTensorRank
import all InvariantTensorRank.Mixed
import all InvariantTensorRank.Packing
import all InvariantTensorRank.Approximation
import all InvariantTensorRank.Products
import all InvariantTensorRank.Compression
import all InvariantTensorRank.Point
import all InvariantTensorRank.Uniform
import all InvariantTensorRank.AllLengths
import all InvariantTensorRank.Restriction
import all InvariantTensorRank.Content
import all InvariantTensorRank.Bundle
import all InvariantTensorRank.Rows
import all InvariantTensorRank.Pinned
import all InvariantTensorRank.Hypercube
import all InvariantTensorRank.Locality
import all InvariantTensorRank.Orbit
import all InvariantTensorRank.Incidence
import all InvariantTensorRank.Singleton
import all InvariantTensorRank.Multiplicity
import all InvariantTensorRank.Broadcast
import all InvariantTensorRank.Encoding
import all InvariantTensorRank.Chunks
import all InvariantTensorRank.Binary
import all InvariantTensorRank.GraphBound
import all InvariantTensorRank.Domains
import all InvariantTensorRank.Tags
import all InvariantTensorRank.Signs
import all InvariantTensorRank.Cancel
import all InvariantTensorRank.Complete
import all InvariantTensorRank.Probe
import all InvariantTensorRank.Extraction
import all InvariantTensorRank.Absorb
import all InvariantTensorRank.Support
import all InvariantTensorRank.Sparse
import all InvariantTensorRank.Relative
import all InvariantTensorRank.Asymptotic
import all InvariantTensorRank.Blocks
import all InvariantTensorRank.Contraction
import all InvariantTensorRank.Cost
import all InvariantTensorRank.Descent
import all InvariantTensorRank.Dual
import all InvariantTensorRank.Envelope
import all InvariantTensorRank.Extension
import all InvariantTensorRank.Factors
import all InvariantTensorRank.Flag
import all InvariantTensorRank.Forms
import all InvariantTensorRank.Gauss
import all InvariantTensorRank.Generators
import all InvariantTensorRank.Grid
import all InvariantTensorRank.Interleave
import all InvariantTensorRank.JetIdeal
import all InvariantTensorRank.Joint
import all InvariantTensorRank.Layers
import all InvariantTensorRank.MixedPowers
import all InvariantTensorRank.Normalization
import all InvariantTensorRank.Ordered
import all InvariantTensorRank.Pivots
import all InvariantTensorRank.Product
import all InvariantTensorRank.Rational
import all InvariantTensorRank.Rees
import all InvariantTensorRank.Sharp
import all InvariantTensorRank.Short
import all InvariantTensorRank.Simplex
import all InvariantTensorRank.Small
import all InvariantTensorRank.Specialization
import all InvariantTensorRank.Taylor
import all InvariantTensorRank.Tensor
import all InvariantTensorRank.Threshold
import all InvariantTensorRank.Top
import all InvariantTensorRank.Weighted
import all InvariantTensorRank.Witness
import all InvariantTensorRank.Words
import all InvariantTensorRank.Exponent
import all InvariantTensorRank.FixedGraph
import all InvariantTensorRank.Leading
import all InvariantTensorRank.Power
import all InvariantTensorRank.Powers
import all InvariantTensorRank.Unlabelled
import all InvariantTensorRank.UnlabelledProfile
import all InvariantTensorRank.UnlabelledUpper
import all InvariantTensorRank.FiniteRates
import all InvariantTensorRank.DisjointSwaps
import all InvariantTensorRank.LogScale
import all InvariantTensorRank.LogRanks
import all InvariantTensorRank.LogLimits
import all InvariantTensorRank.Coordinates
import all InvariantTensorRank.Balanced
import all InvariantTensorRank.BlockCoordinates
import all InvariantTensorRank.BundleExtensions
import all InvariantTensorRank.GraphComparison
import all InvariantTensorRank.GraphCoordinates
import all InvariantTensorRank.PivotDimension
import all InvariantTensorRank.PowerGrowth
import all InvariantTensorRank.ProfileRelative
import all InvariantTensorRank.RequestSets

#check InvariantTensorRank.Requests.absorb
#print InvariantTensorRank.Requests.absorb
#print axioms InvariantTensorRank.Requests.absorb

#check InvariantTensorRank.Requests.choose_width
#print InvariantTensorRank.Requests.choose_width
#print axioms InvariantTensorRank.Requests.choose_width

#check InvariantTensorRank.Requests.dense_threshold
#print InvariantTensorRank.Requests.dense_threshold
#print axioms InvariantTensorRank.Requests.dense_threshold

#check InvariantTensorRank.Tensor.invariantSpace
#print InvariantTensorRank.Tensor.invariantSpace
#print axioms InvariantTensorRank.Tensor.invariantSpace

#check InvariantTensorRank.Tensor.tableEquiv
#print InvariantTensorRank.Tensor.tableEquiv
#print axioms InvariantTensorRank.Tensor.tableEquiv

#check InvariantTensorRank.Tensor.invariant_dimension
#print InvariantTensorRank.Tensor.invariant_dimension
#print axioms InvariantTensorRank.Tensor.invariant_dimension

#check InvariantTensorRank.commonBound
#print InvariantTensorRank.commonBound
#print axioms InvariantTensorRank.commonBound

#check InvariantTensorRank.common_exists
#print InvariantTensorRank.common_exists
#print axioms InvariantTensorRank.common_exists

#check InvariantTensorRank.all_lengths
#print InvariantTensorRank.all_lengths
#print axioms InvariantTensorRank.all_lengths

#check InvariantTensorRank.Test.old_span
#print InvariantTensorRank.Test.old_span
#print axioms InvariantTensorRank.Test.old_span

#check InvariantTensorRank.Test.new_packet
#print InvariantTensorRank.Test.new_packet
#print axioms InvariantTensorRank.Test.new_packet

#check InvariantTensorRank.finite_approximation
#print InvariantTensorRank.finite_approximation
#print axioms InvariantTensorRank.finite_approximation

#check InvariantTensorRank.Tensor.rootRank
#print InvariantTensorRank.Tensor.rootRank
#print axioms InvariantTensorRank.Tensor.rootRank

#check InvariantTensorRank.Tensor.asymptoticRank
#print InvariantTensorRank.Tensor.asymptoticRank
#print axioms InvariantTensorRank.Tensor.asymptoticRank

#check InvariantTensorRank.Tensor.root_nonneg
#print InvariantTensorRank.Tensor.root_nonneg
#print axioms InvariantTensorRank.Tensor.root_nonneg

#check InvariantTensorRank.Tensor.root_bdd
#print InvariantTensorRank.Tensor.root_bdd
#print axioms InvariantTensorRank.Tensor.root_bdd

#check InvariantTensorRank.Tensor.asymptotic_nonneg
#print InvariantTensorRank.Tensor.asymptotic_nonneg
#print axioms InvariantTensorRank.Tensor.asymptotic_nonneg

#check InvariantTensorRank.Tensor.asymptotic_le_rank
#print InvariantTensorRank.Tensor.asymptotic_le_rank
#print axioms InvariantTensorRank.Tensor.asymptotic_le_rank

#check InvariantTensorRank.Tensor.one_le_asymptotic
#print InvariantTensorRank.Tensor.one_le_asymptotic
#print axioms InvariantTensorRank.Tensor.one_le_asymptotic

#check InvariantTensorRank.Tensor.asymptotic_pull
#print InvariantTensorRank.Tensor.asymptotic_pull
#print axioms InvariantTensorRank.Tensor.asymptotic_pull

#check InvariantTensorRank.Tensor.rank_power_mul
#print InvariantTensorRank.Tensor.rank_power_mul
#print axioms InvariantTensorRank.Tensor.rank_power_mul

#check InvariantTensorRank.Tensor.geometric
#print InvariantTensorRank.Tensor.geometric
#print axioms InvariantTensorRank.Tensor.geometric

#check InvariantTensorRank.Tensor.Invariant
#print InvariantTensorRank.Tensor.Invariant
#print axioms InvariantTensorRank.Tensor.Invariant

#check InvariantTensorRank.Tensor.slice
#print InvariantTensorRank.Tensor.slice
#print axioms InvariantTensorRank.Tensor.slice

#check InvariantTensorRank.Tensor.rank_slice
#print InvariantTensorRank.Tensor.rank_slice
#print axioms InvariantTensorRank.Tensor.rank_slice

#check InvariantTensorRank.Tensor.asymptotic_slice
#print InvariantTensorRank.Tensor.asymptotic_slice
#print axioms InvariantTensorRank.Tensor.asymptotic_slice

#check InvariantTensorRank.Tensor.invariant_slice
#print InvariantTensorRank.Tensor.invariant_slice
#print axioms InvariantTensorRank.Tensor.invariant_slice

#check InvariantTensorRank.Requests.Bits
#print InvariantTensorRank.Requests.Bits
#print axioms InvariantTensorRank.Requests.Bits

#check InvariantTensorRank.Requests.bitReindex
#print InvariantTensorRank.Requests.bitReindex
#print axioms InvariantTensorRank.Requests.bitReindex

#check InvariantTensorRank.Requests.bit
#print InvariantTensorRank.Requests.bit
#print axioms InvariantTensorRank.Requests.bit

#check InvariantTensorRank.Requests.graph
#print InvariantTensorRank.Requests.graph
#print axioms InvariantTensorRank.Requests.graph

#check InvariantTensorRank.Requests.bit_product
#print InvariantTensorRank.Requests.bit_product
#print axioms InvariantTensorRank.Requests.bit_product

#check InvariantTensorRank.Requests.bit_graph
#print InvariantTensorRank.Requests.bit_graph
#print axioms InvariantTensorRank.Requests.bit_graph

#check InvariantTensorRank.Requests.graph_bit
#print InvariantTensorRank.Requests.graph_bit
#print axioms InvariantTensorRank.Requests.graph_bit

#check InvariantTensorRank.Requests.graph_control
#print InvariantTensorRank.Requests.graph_control
#print axioms InvariantTensorRank.Requests.graph_control

#check InvariantTensorRank.Block.letter
#print InvariantTensorRank.Block.letter
#print axioms InvariantTensorRank.Block.letter

#check InvariantTensorRank.Block.read
#print InvariantTensorRank.Block.read
#print axioms InvariantTensorRank.Block.read

#check InvariantTensorRank.Block.letter_read
#print InvariantTensorRank.Block.letter_read
#print axioms InvariantTensorRank.Block.letter_read

#check InvariantTensorRank.Block.lift
#print InvariantTensorRank.Block.lift
#print axioms InvariantTensorRank.Block.lift

#check InvariantTensorRank.Block.lift_read
#print InvariantTensorRank.Block.lift_read
#print axioms InvariantTensorRank.Block.lift_read

#check InvariantTensorRank.Block.group
#print InvariantTensorRank.Block.group
#print axioms InvariantTensorRank.Block.group

#check InvariantTensorRank.Block.coords
#print InvariantTensorRank.Block.coords
#print axioms InvariantTensorRank.Block.coords

#check InvariantTensorRank.Block.group_perm
#print InvariantTensorRank.Block.group_perm
#print axioms InvariantTensorRank.Block.group_perm

#check InvariantTensorRank.Block.symmetric_coords
#print InvariantTensorRank.Block.symmetric_coords
#print axioms InvariantTensorRank.Block.symmetric_coords

#check InvariantTensorRank.Block.lift_coords
#print InvariantTensorRank.Block.lift_coords
#print axioms InvariantTensorRank.Block.lift_coords

#check InvariantTensorRank.Block.fixWord
#print InvariantTensorRank.Block.fixWord
#print axioms InvariantTensorRank.Block.fixWord

#check InvariantTensorRank.Block.lift_fixWord
#print InvariantTensorRank.Block.lift_fixWord
#print axioms InvariantTensorRank.Block.lift_fixWord

#check InvariantTensorRank.Block.rank_group
#print InvariantTensorRank.Block.rank_group
#print axioms InvariantTensorRank.Block.rank_group

#check InvariantTensorRank.Block.rank_lift_coords
#print InvariantTensorRank.Block.rank_lift_coords
#print axioms InvariantTensorRank.Block.rank_lift_coords

#check InvariantTensorRank.Block.asymptotic_lift_coords
#print InvariantTensorRank.Block.asymptotic_lift_coords
#print axioms InvariantTensorRank.Block.asymptotic_lift_coords

#check InvariantTensorRank.Block.asymptotic_fixWord
#print InvariantTensorRank.Block.asymptotic_fixWord
#print axioms InvariantTensorRank.Block.asymptotic_fixWord

#check InvariantTensorRank.Requests.view
#print InvariantTensorRank.Requests.view
#print axioms InvariantTensorRank.Requests.view

#check InvariantTensorRank.Requests.broadcast
#print InvariantTensorRank.Requests.broadcast
#print axioms InvariantTensorRank.Requests.broadcast

#check InvariantTensorRank.Requests.broadcast_map
#print InvariantTensorRank.Requests.broadcast_map
#print axioms InvariantTensorRank.Requests.broadcast_map

#check InvariantTensorRank.Requests.broadcast_samples
#print InvariantTensorRank.Requests.broadcast_samples
#print axioms InvariantTensorRank.Requests.broadcast_samples

#check InvariantTensorRank.Requests.broadcast_lower
#print InvariantTensorRank.Requests.broadcast_lower
#print axioms InvariantTensorRank.Requests.broadcast_lower

#check InvariantTensorRank.Tensor.bundle
#print InvariantTensorRank.Tensor.bundle
#print axioms InvariantTensorRank.Tensor.bundle

#check InvariantTensorRank.Tensor.rank_bundle
#print InvariantTensorRank.Tensor.rank_bundle
#print axioms InvariantTensorRank.Tensor.rank_bundle

#check InvariantTensorRank.Tensor.bundle_add
#print InvariantTensorRank.Tensor.bundle_add
#print axioms InvariantTensorRank.Tensor.bundle_add

#check InvariantTensorRank.Tensor.bundle_lower
#print InvariantTensorRank.Tensor.bundle_lower
#print axioms InvariantTensorRank.Tensor.bundle_lower

#check InvariantTensorRank.power_control
#print InvariantTensorRank.power_control
#print axioms InvariantTensorRank.power_control

#check InvariantTensorRank.residual_power_bound
#print InvariantTensorRank.residual_power_bound
#print axioms InvariantTensorRank.residual_power_bound

#check InvariantTensorRank.bundle_blocks
#print InvariantTensorRank.bundle_blocks
#print axioms InvariantTensorRank.bundle_blocks

#check InvariantTensorRank.bundle_control
#print InvariantTensorRank.bundle_control
#print axioms InvariantTensorRank.bundle_control

#check InvariantTensorRank.Requests.complete
#print InvariantTensorRank.Requests.complete
#print axioms InvariantTensorRank.Requests.complete

#check InvariantTensorRank.Requests.grouped
#print InvariantTensorRank.Requests.grouped
#print axioms InvariantTensorRank.Requests.grouped

#check InvariantTensorRank.Requests.split_group
#print InvariantTensorRank.Requests.split_group
#print axioms InvariantTensorRank.Requests.split_group

#check InvariantTensorRank.Requests.Place
#print InvariantTensorRank.Requests.Place
#print axioms InvariantTensorRank.Requests.Place

#check InvariantTensorRank.Requests.pack
#print InvariantTensorRank.Requests.pack
#print axioms InvariantTensorRank.Requests.pack

#check InvariantTensorRank.Requests.grouped_agree
#print InvariantTensorRank.Requests.grouped_agree
#print axioms InvariantTensorRank.Requests.grouped_agree

#check InvariantTensorRank.Requests.score
#print InvariantTensorRank.Requests.score
#print axioms InvariantTensorRank.Requests.score

#check InvariantTensorRank.Requests.cancellation
#print InvariantTensorRank.Requests.cancellation
#print axioms InvariantTensorRank.Requests.cancellation

#check InvariantTensorRank.Requests.summary
#print InvariantTensorRank.Requests.summary
#print axioms InvariantTensorRank.Requests.summary

#check InvariantTensorRank.Requests.canonical
#print InvariantTensorRank.Requests.canonical
#print axioms InvariantTensorRank.Requests.canonical

#check InvariantTensorRank.Requests.summary_perm
#print InvariantTensorRank.Requests.summary_perm
#print axioms InvariantTensorRank.Requests.summary_perm

#check InvariantTensorRank.Requests.summary_card
#print InvariantTensorRank.Requests.summary_card
#print axioms InvariantTensorRank.Requests.summary_card

#check InvariantTensorRank.Requests.canonical_piece
#print InvariantTensorRank.Requests.canonical_piece
#print axioms InvariantTensorRank.Requests.canonical_piece

#check InvariantTensorRank.Requests.diagram_upper
#print InvariantTensorRank.Requests.diagram_upper
#print axioms InvariantTensorRank.Requests.diagram_upper

#check InvariantTensorRank.Requests.complete_le
#print InvariantTensorRank.Requests.complete_le
#print axioms InvariantTensorRank.Requests.complete_le

#check InvariantTensorRank.Requests.complete_full
#print InvariantTensorRank.Requests.complete_full
#print axioms InvariantTensorRank.Requests.complete_full

#check InvariantTensorRank.Requests.score_ne
#print InvariantTensorRank.Requests.score_ne
#print axioms InvariantTensorRank.Requests.score_ne

#check InvariantTensorRank.Requests.complete_sum
#print InvariantTensorRank.Requests.complete_sum
#print axioms InvariantTensorRank.Requests.complete_sum

#check InvariantTensorRank.Tensor.rank_sum
#print InvariantTensorRank.Tensor.rank_sum
#print axioms InvariantTensorRank.Tensor.rank_sum

#check InvariantTensorRank.Tensor.rank_sum_le
#print InvariantTensorRank.Tensor.rank_sum_le
#print axioms InvariantTensorRank.Tensor.rank_sum_le

#check InvariantTensorRank.Tensor.rank_span
#print InvariantTensorRank.Tensor.rank_span
#print axioms InvariantTensorRank.Tensor.rank_span

#check InvariantTensorRank.Tensor.rank_slices
#print InvariantTensorRank.Tensor.rank_slices
#print axioms InvariantTensorRank.Tensor.rank_slices

#check InvariantTensorRank.Tensor.card_words
#print InvariantTensorRank.Tensor.card_words
#print axioms InvariantTensorRank.Tensor.card_words

#check InvariantTensorRank.Tensor.rank_remainder
#print InvariantTensorRank.Tensor.rank_remainder
#print axioms InvariantTensorRank.Tensor.rank_remainder

#check InvariantTensorRank.Block.liftLinear
#print InvariantTensorRank.Block.liftLinear
#print axioms InvariantTensorRank.Block.liftLinear

#check InvariantTensorRank.Block.compress
#print InvariantTensorRank.Block.compress
#print axioms InvariantTensorRank.Block.compress

#check InvariantTensorRank.Word.Content
#print InvariantTensorRank.Word.Content
#print axioms InvariantTensorRank.Word.Content

#check InvariantTensorRank.Word.act
#print InvariantTensorRank.Word.act
#print axioms InvariantTensorRank.Word.act

#check InvariantTensorRank.Tensor.contentInvariant
#print InvariantTensorRank.Tensor.contentInvariant
#print axioms InvariantTensorRank.Tensor.contentInvariant

#check InvariantTensorRank.Tensor.pad
#print InvariantTensorRank.Tensor.pad
#print axioms InvariantTensorRank.Tensor.pad

#check InvariantTensorRank.Tensor.unpad
#print InvariantTensorRank.Tensor.unpad
#print axioms InvariantTensorRank.Tensor.unpad

#check InvariantTensorRank.Tensor.pad_ranks
#print InvariantTensorRank.Tensor.pad_ranks
#print axioms InvariantTensorRank.Tensor.pad_ranks

#check InvariantTensorRank.Tensor.pad_invariant
#print InvariantTensorRank.Tensor.pad_invariant
#print axioms InvariantTensorRank.Tensor.pad_invariant

#check InvariantTensorRank.dense
#print InvariantTensorRank.dense
#print axioms InvariantTensorRank.dense

#check InvariantTensorRank.subspace_transfer
#print InvariantTensorRank.subspace_transfer
#print axioms InvariantTensorRank.subspace_transfer

#check InvariantTensorRank.Word.jointIndex
#print InvariantTensorRank.Word.jointIndex
#print axioms InvariantTensorRank.Word.jointIndex

#check InvariantTensorRank.Word.index_mul_X
#print InvariantTensorRank.Word.index_mul_X
#print axioms InvariantTensorRank.Word.index_mul_X

#check InvariantTensorRank.Word.index_monomial
#print InvariantTensorRank.Word.index_monomial
#print axioms InvariantTensorRank.Word.index_monomial

#check InvariantTensorRank.Word.full
#print InvariantTensorRank.Word.full
#print axioms InvariantTensorRank.Word.full

#check InvariantTensorRank.Word.full_pow
#print InvariantTensorRank.Word.full_pow
#print axioms InvariantTensorRank.Word.full_pow

#check InvariantTensorRank.Word.full_taylor
#print InvariantTensorRank.Word.full_taylor
#print axioms InvariantTensorRank.Word.full_taylor

#check InvariantTensorRank.Word.taylor_entry
#print InvariantTensorRank.Word.taylor_entry
#print axioms InvariantTensorRank.Word.taylor_entry

#check InvariantTensorRank.Word.value_entry
#print InvariantTensorRank.Word.value_entry
#print axioms InvariantTensorRank.Word.value_entry

#check InvariantTensorRank.Word.symmetric_tail
#print InvariantTensorRank.Word.symmetric_tail
#print axioms InvariantTensorRank.Word.symmetric_tail

#check InvariantTensorRank.Word.form_taylor
#print InvariantTensorRank.Word.form_taylor
#print axioms InvariantTensorRank.Word.form_taylor

#check InvariantTensorRank.Word.copies
#print InvariantTensorRank.Word.copies
#print axioms InvariantTensorRank.Word.copies

#check InvariantTensorRank.Word.prod_monomial
#print InvariantTensorRank.Word.prod_monomial
#print axioms InvariantTensorRank.Word.prod_monomial

#check InvariantTensorRank.Word.form_copies
#print InvariantTensorRank.Word.form_copies
#print axioms InvariantTensorRank.Word.form_copies

#check InvariantTensorRank.Word.form_single
#print InvariantTensorRank.Word.form_single
#print axioms InvariantTensorRank.Word.form_single

#check InvariantTensorRank.Block.rank_copies
#print InvariantTensorRank.Block.rank_copies
#print axioms InvariantTensorRank.Block.rank_copies

#check InvariantTensorRank.Block.Cost
#print InvariantTensorRank.Block.Cost
#print axioms InvariantTensorRank.Block.Cost

#check InvariantTensorRank.Block.Cost.mono
#print InvariantTensorRank.Block.Cost.mono
#print axioms InvariantTensorRank.Block.Cost.mono

#check InvariantTensorRank.Block.Cost.nonneg
#print InvariantTensorRank.Block.Cost.nonneg
#print axioms InvariantTensorRank.Block.Cost.nonneg

#check InvariantTensorRank.Block.Cost.mul
#print InvariantTensorRank.Block.Cost.mul
#print axioms InvariantTensorRank.Block.Cost.mul

#check InvariantTensorRank.Block.Cost.scalar
#print InvariantTensorRank.Block.Cost.scalar
#print axioms InvariantTensorRank.Block.Cost.scalar

#check InvariantTensorRank.Block.Cost.residual
#print InvariantTensorRank.Block.Cost.residual
#print axioms InvariantTensorRank.Block.Cost.residual

#check InvariantTensorRank.Block.Cost.one
#print InvariantTensorRank.Block.Cost.one
#print axioms InvariantTensorRank.Block.Cost.one

#check InvariantTensorRank.Block.Cost.prod
#print InvariantTensorRank.Block.Cost.prod
#print axioms InvariantTensorRank.Block.Cost.prod

#check InvariantTensorRank.Block.Cost.copies_bound
#print InvariantTensorRank.Block.Cost.copies_bound
#print axioms InvariantTensorRank.Block.Cost.copies_bound

#check InvariantTensorRank.Tensor.le_of_all_powers
#print InvariantTensorRank.Tensor.le_of_all_powers
#print axioms InvariantTensorRank.Tensor.le_of_all_powers

#check InvariantTensorRank.Tensor.asymptotic_pow
#print InvariantTensorRank.Tensor.asymptotic_pow
#print axioms InvariantTensorRank.Tensor.asymptotic_pow

#check InvariantTensorRank.Tensor.rank_extend
#print InvariantTensorRank.Tensor.rank_extend
#print axioms InvariantTensorRank.Tensor.rank_extend

#check InvariantTensorRank.Tensor.power_extend
#print InvariantTensorRank.Tensor.power_extend
#print axioms InvariantTensorRank.Tensor.power_extend

#check InvariantTensorRank.Tensor.asymptotic_extend
#print InvariantTensorRank.Tensor.asymptotic_extend
#print axioms InvariantTensorRank.Tensor.asymptotic_extend

#check InvariantTensorRank.Tensor.rank_reindex_power
#print InvariantTensorRank.Tensor.rank_reindex_power
#print axioms InvariantTensorRank.Tensor.rank_reindex_power

#check InvariantTensorRank.Tensor.rank_finite_extension
#print InvariantTensorRank.Tensor.rank_finite_extension
#print axioms InvariantTensorRank.Tensor.rank_finite_extension

#check InvariantTensorRank.Tensor.descend_power
#print InvariantTensorRank.Tensor.descend_power
#print axioms InvariantTensorRank.Tensor.descend_power

#check InvariantTensorRank.Tensor.finite_witness
#print InvariantTensorRank.Tensor.finite_witness
#print axioms InvariantTensorRank.Tensor.finite_witness

#check InvariantTensorRank.Tensor.asymptotic_algebraic
#print InvariantTensorRank.Tensor.asymptotic_algebraic
#print axioms InvariantTensorRank.Tensor.asymptotic_algebraic

#check InvariantTensorRank.Tensor.moveColumn
#print InvariantTensorRank.Tensor.moveColumn
#print axioms InvariantTensorRank.Tensor.moveColumn

#check InvariantTensorRank.Tensor.alternating
#print InvariantTensorRank.Tensor.alternating
#print axioms InvariantTensorRank.Tensor.alternating

#check InvariantTensorRank.Tensor.alternating_row
#print InvariantTensorRank.Tensor.alternating_row
#print axioms InvariantTensorRank.Tensor.alternating_row

#check InvariantTensorRank.Tensor.alternating_zero
#print InvariantTensorRank.Tensor.alternating_zero
#print axioms InvariantTensorRank.Tensor.alternating_zero

#check InvariantTensorRank.Tensor.row_low_zero
#print InvariantTensorRank.Tensor.row_low_zero
#print axioms InvariantTensorRank.Tensor.row_low_zero

#check InvariantTensorRank.Tensor.disjoint_swaps
#print InvariantTensorRank.Tensor.disjoint_swaps
#print axioms InvariantTensorRank.Tensor.disjoint_swaps

#check InvariantTensorRank.Requests.frequent
#print InvariantTensorRank.Requests.frequent
#print axioms InvariantTensorRank.Requests.frequent

#check InvariantTensorRank.Requests.Exterior
#print InvariantTensorRank.Requests.Exterior
#print axioms InvariantTensorRank.Requests.Exterior

#check InvariantTensorRank.Requests.Layout
#print InvariantTensorRank.Requests.Layout
#print axioms InvariantTensorRank.Requests.Layout

#check InvariantTensorRank.Requests.sigmaCompat
#print InvariantTensorRank.Requests.sigmaCompat
#print axioms InvariantTensorRank.Requests.sigmaCompat

#check InvariantTensorRank.Requests.shift
#print InvariantTensorRank.Requests.shift
#print axioms InvariantTensorRank.Requests.shift

#check InvariantTensorRank.Requests.shift_apply
#print InvariantTensorRank.Requests.shift_apply
#print axioms InvariantTensorRank.Requests.shift_apply

#check InvariantTensorRank.Requests.shift_outside
#print InvariantTensorRank.Requests.shift_outside
#print axioms InvariantTensorRank.Requests.shift_outside

#check InvariantTensorRank.Requests.allocate
#print InvariantTensorRank.Requests.allocate
#print axioms InvariantTensorRank.Requests.allocate

#check InvariantTensorRank.entryDual
#print InvariantTensorRank.entryDual
#print axioms InvariantTensorRank.entryDual

#check InvariantTensorRank.readCoord
#print InvariantTensorRank.readCoord
#print axioms InvariantTensorRank.readCoord

#check InvariantTensorRank.readCoord_apply
#print InvariantTensorRank.readCoord_apply
#print axioms InvariantTensorRank.readCoord_apply

#check InvariantTensorRank.dual_eval
#print InvariantTensorRank.dual_eval
#print axioms InvariantTensorRank.dual_eval

#check InvariantTensorRank.ordered_transfer
#print InvariantTensorRank.ordered_transfer
#print axioms InvariantTensorRank.ordered_transfer

#check InvariantTensorRank.readCoord_tail
#print InvariantTensorRank.readCoord_tail
#print axioms InvariantTensorRank.readCoord_tail

#check InvariantTensorRank.Requests.active
#print InvariantTensorRank.Requests.active
#print axioms InvariantTensorRank.Requests.active

#check InvariantTensorRank.Requests.fits
#print InvariantTensorRank.Requests.fits
#print axioms InvariantTensorRank.Requests.fits

#check InvariantTensorRank.Requests.fits_iff
#print InvariantTensorRank.Requests.fits_iff
#print axioms InvariantTensorRank.Requests.fits_iff

#check InvariantTensorRank.Requests.encode
#print InvariantTensorRank.Requests.encode
#print axioms InvariantTensorRank.Requests.encode

#check InvariantTensorRank.Requests.piece
#print InvariantTensorRank.Requests.piece
#print axioms InvariantTensorRank.Requests.piece

#check InvariantTensorRank.Requests.piece_sum
#print InvariantTensorRank.Requests.piece_sum
#print axioms InvariantTensorRank.Requests.piece_sum

#check InvariantTensorRank.Requests.piece_perm
#print InvariantTensorRank.Requests.piece_perm
#print axioms InvariantTensorRank.Requests.piece_perm

#check InvariantTensorRank.Requests.piece_rank
#print InvariantTensorRank.Requests.piece_rank
#print axioms InvariantTensorRank.Requests.piece_rank

#check InvariantTensorRank.Requests.sharing
#print InvariantTensorRank.Requests.sharing
#print axioms InvariantTensorRank.Requests.sharing

#check InvariantTensorRank.Requests.maximal_sharing
#print InvariantTensorRank.Requests.maximal_sharing
#print axioms InvariantTensorRank.Requests.maximal_sharing

#check InvariantTensorRank.Requests.sharing_lower
#print InvariantTensorRank.Requests.sharing_lower
#print axioms InvariantTensorRank.Requests.sharing_lower

#check InvariantTensorRank.Requests.rank_envelope
#print InvariantTensorRank.Requests.rank_envelope
#print axioms InvariantTensorRank.Requests.rank_envelope

#check InvariantTensorRank.Requests.broadcast_upper
#print InvariantTensorRank.Requests.broadcast_upper
#print axioms InvariantTensorRank.Requests.broadcast_upper

#check InvariantTensorRank.Requests.rate
#print InvariantTensorRank.Requests.rate
#print axioms InvariantTensorRank.Requests.rate

#check InvariantTensorRank.Requests.rate_bounds
#print InvariantTensorRank.Requests.rate_bounds
#print axioms InvariantTensorRank.Requests.rate_bounds

#check InvariantTensorRank.Tensor.descend_arbitrary
#print InvariantTensorRank.Tensor.descend_arbitrary
#print axioms InvariantTensorRank.Tensor.descend_arbitrary

#check InvariantTensorRank.Tensor.arbitrary_extension
#print InvariantTensorRank.Tensor.arbitrary_extension
#print axioms InvariantTensorRank.Tensor.arbitrary_extension

#check InvariantTensorRank.Requests.regular
#print InvariantTensorRank.Requests.regular
#print axioms InvariantTensorRank.Requests.regular

#check InvariantTensorRank.Requests.supportBound
#print InvariantTensorRank.Requests.supportBound
#print axioms InvariantTensorRank.Requests.supportBound

#check InvariantTensorRank.Requests.network
#print InvariantTensorRank.Requests.network
#print axioms InvariantTensorRank.Requests.network

#check InvariantTensorRank.Requests.maximal_extract
#print InvariantTensorRank.Requests.maximal_extract
#print axioms InvariantTensorRank.Requests.maximal_extract

#check InvariantTensorRank.Requests.network_mono
#print InvariantTensorRank.Requests.network_mono
#print axioms InvariantTensorRank.Requests.network_mono

#check InvariantTensorRank.Requests.extraction
#print InvariantTensorRank.Requests.extraction
#print axioms InvariantTensorRank.Requests.extraction

#check InvariantTensorRank.Requests.count_complete
#print InvariantTensorRank.Requests.count_complete
#print axioms InvariantTensorRank.Requests.count_complete

#check InvariantTensorRank.Requests.extract_factor
#print InvariantTensorRank.Requests.extract_factor
#print axioms InvariantTensorRank.Requests.extract_factor

#check InvariantTensorRank.Requests.finite_rates
#print InvariantTensorRank.Requests.finite_rates
#print axioms InvariantTensorRank.Requests.finite_rates

#check InvariantTensorRank.Requests.polynomial_support
#print InvariantTensorRank.Requests.polynomial_support
#print axioms InvariantTensorRank.Requests.polynomial_support

#check InvariantTensorRank.Requests.square_root_width
#print InvariantTensorRank.Requests.square_root_width
#print axioms InvariantTensorRank.Requests.square_root_width

#check InvariantTensorRank.Requests.polynomial_expansion
#print InvariantTensorRank.Requests.polynomial_expansion
#print axioms InvariantTensorRank.Requests.polynomial_expansion

#check InvariantTensorRank.Requests.unitGraph
#print InvariantTensorRank.Requests.unitGraph
#print axioms InvariantTensorRank.Requests.unitGraph

#check InvariantTensorRank.Requests.broadcast_power
#print InvariantTensorRank.Requests.broadcast_power
#print axioms InvariantTensorRank.Requests.broadcast_power

#check InvariantTensorRank.Requests.graph_exponent
#print InvariantTensorRank.Requests.graph_exponent
#print axioms InvariantTensorRank.Requests.graph_exponent

#check InvariantTensorRank.Requests.fixed_graph_control
#print InvariantTensorRank.Requests.fixed_graph_control
#print axioms InvariantTensorRank.Requests.fixed_graph_control

#check InvariantTensorRank.flag_selection
#print InvariantTensorRank.flag_selection
#print axioms InvariantTensorRank.flag_selection

#check InvariantTensorRank.OrderedBasis
#print InvariantTensorRank.OrderedBasis
#print axioms InvariantTensorRank.OrderedBasis

#check InvariantTensorRank.initial
#print InvariantTensorRank.initial
#print axioms InvariantTensorRank.initial

#check InvariantTensorRank.span_extend
#print InvariantTensorRank.span_extend
#print axioms InvariantTensorRank.span_extend

#check InvariantTensorRank.ordered_basis
#print InvariantTensorRank.ordered_basis
#print axioms InvariantTensorRank.ordered_basis

#check InvariantTensorRank.Word.counts
#print InvariantTensorRank.Word.counts
#print axioms InvariantTensorRank.Word.counts

#check InvariantTensorRank.Word.counts_degree
#print InvariantTensorRank.Word.counts_degree
#print axioms InvariantTensorRank.Word.counts_degree

#check InvariantTensorRank.Word.counts_profile
#print InvariantTensorRank.Word.counts_profile
#print axioms InvariantTensorRank.Word.counts_profile

#check InvariantTensorRank.Word.perm_of_counts
#print InvariantTensorRank.Word.perm_of_counts
#print axioms InvariantTensorRank.Word.perm_of_counts

#check InvariantTensorRank.Word.exists_counts
#print InvariantTensorRank.Word.exists_counts
#print axioms InvariantTensorRank.Word.exists_counts

#check InvariantTensorRank.Word.counts_append
#print InvariantTensorRank.Word.counts_append
#print axioms InvariantTensorRank.Word.counts_append

#check InvariantTensorRank.Word.Symmetric
#print InvariantTensorRank.Word.Symmetric
#print axioms InvariantTensorRank.Word.Symmetric

#check InvariantTensorRank.Word.permute
#print InvariantTensorRank.Word.permute
#print axioms InvariantTensorRank.Word.permute

#check InvariantTensorRank.Word.join
#print InvariantTensorRank.Word.join
#print axioms InvariantTensorRank.Word.join

#check InvariantTensorRank.Word.symm_eq
#print InvariantTensorRank.Word.symm_eq
#print axioms InvariantTensorRank.Word.symm_eq

#check InvariantTensorRank.Word.symSum
#print InvariantTensorRank.Word.symSum
#print axioms InvariantTensorRank.Word.symSum

#check InvariantTensorRank.Word.symmetric_sum
#print InvariantTensorRank.Word.symmetric_sum
#print axioms InvariantTensorRank.Word.symmetric_sum

#check InvariantTensorRank.Word.form
#print InvariantTensorRank.Word.form
#print axioms InvariantTensorRank.Word.form

#check InvariantTensorRank.Word.formLinear
#print InvariantTensorRank.Word.formLinear
#print axioms InvariantTensorRank.Word.formLinear

#check InvariantTensorRank.Word.form_homogeneous
#print InvariantTensorRank.Word.form_homogeneous
#print axioms InvariantTensorRank.Word.form_homogeneous

#check InvariantTensorRank.Word.form_permute
#print InvariantTensorRank.Word.form_permute
#print axioms InvariantTensorRank.Word.form_permute

#check InvariantTensorRank.Word.form_join
#print InvariantTensorRank.Word.form_join
#print axioms InvariantTensorRank.Word.form_join

#check InvariantTensorRank.Word.form_coeff
#print InvariantTensorRank.Word.form_coeff
#print axioms InvariantTensorRank.Word.form_coeff

#check InvariantTensorRank.Word.symm_coeff
#print InvariantTensorRank.Word.symm_coeff
#print axioms InvariantTensorRank.Word.symm_coeff

#check InvariantTensorRank.Word.form_injective
#print InvariantTensorRank.Word.form_injective
#print axioms InvariantTensorRank.Word.form_injective

#check InvariantTensorRank.Word.form_ne_zero
#print InvariantTensorRank.Word.form_ne_zero
#print axioms InvariantTensorRank.Word.form_ne_zero

#check InvariantTensorRank.Word.form_symSum
#print InvariantTensorRank.Word.form_symSum
#print axioms InvariantTensorRank.Word.form_symSum

#check InvariantTensorRank.Word.recover_span
#print InvariantTensorRank.Word.recover_span
#print axioms InvariantTensorRank.Word.recover_span

#check InvariantTensorRank.Block.rank_permute
#print InvariantTensorRank.Block.rank_permute
#print axioms InvariantTensorRank.Block.rank_permute

#check InvariantTensorRank.Block.rank_join
#print InvariantTensorRank.Block.rank_join
#print axioms InvariantTensorRank.Block.rank_join

#check InvariantTensorRank.Block.low
#print InvariantTensorRank.Block.low
#print axioms InvariantTensorRank.Block.low

#check InvariantTensorRank.Block.rank_from_form
#print InvariantTensorRank.Block.rank_from_form
#print axioms InvariantTensorRank.Block.rank_from_form

#check InvariantTensorRank.gauss
#print InvariantTensorRank.gauss
#print axioms InvariantTensorRank.gauss

#check InvariantTensorRank.le_gauss
#print InvariantTensorRank.le_gauss
#print axioms InvariantTensorRank.le_gauss

#check InvariantTensorRank.gauss_le
#print InvariantTensorRank.gauss_le
#print axioms InvariantTensorRank.gauss_le

#check InvariantTensorRank.gauss_min
#print InvariantTensorRank.gauss_min
#print axioms InvariantTensorRank.gauss_min

#check InvariantTensorRank.gauss_monomial
#print InvariantTensorRank.gauss_monomial
#print axioms InvariantTensorRank.gauss_monomial

#check InvariantTensorRank.gauss_add
#print InvariantTensorRank.gauss_add
#print axioms InvariantTensorRank.gauss_add

#check InvariantTensorRank.gauss_mul
#print InvariantTensorRank.gauss_mul
#print axioms InvariantTensorRank.gauss_mul

#check InvariantTensorRank.gaussValuation
#print InvariantTensorRank.gaussValuation
#print axioms InvariantTensorRank.gaussValuation

#check InvariantTensorRank.Tensor.rationalSpan
#print InvariantTensorRank.Tensor.rationalSpan
#print axioms InvariantTensorRank.Tensor.rationalSpan

#check InvariantTensorRank.Tensor.rationalSpan_mono
#print InvariantTensorRank.Tensor.rationalSpan_mono
#print axioms InvariantTensorRank.Tensor.rationalSpan_mono

#check InvariantTensorRank.Tensor.rank_in_span
#print InvariantTensorRank.Tensor.rank_in_span
#print axioms InvariantTensorRank.Tensor.rank_in_span

#check InvariantTensorRank.Tensor.pure_cover
#print InvariantTensorRank.Tensor.pure_cover
#print axioms InvariantTensorRank.Tensor.pure_cover

#check InvariantTensorRank.Tensor.row_cover
#print InvariantTensorRank.Tensor.row_cover
#print axioms InvariantTensorRank.Tensor.row_cover

#check InvariantTensorRank.profileCount
#print InvariantTensorRank.profileCount
#print axioms InvariantTensorRank.profileCount

#check InvariantTensorRank.generators
#print InvariantTensorRank.generators
#print axioms InvariantTensorRank.generators

#check InvariantTensorRank.Requests.broadcast_value
#print InvariantTensorRank.Requests.broadcast_value
#print axioms InvariantTensorRank.Requests.broadcast_value

#check InvariantTensorRank.Requests.broadcast_mono
#print InvariantTensorRank.Requests.broadcast_mono
#print axioms InvariantTensorRank.Requests.broadcast_mono

#check InvariantTensorRank.Requests.count_true
#print InvariantTensorRank.Requests.count_true
#print axioms InvariantTensorRank.Requests.count_true

#check InvariantTensorRank.Requests.broadcast_volume_double
#print InvariantTensorRank.Requests.broadcast_volume_double
#print axioms InvariantTensorRank.Requests.broadcast_volume_double

#check InvariantTensorRank.Requests.broadcast_volume
#print InvariantTensorRank.Requests.broadcast_volume
#print axioms InvariantTensorRank.Requests.broadcast_volume

#check InvariantTensorRank.Block.sublevel
#print InvariantTensorRank.Block.sublevel
#print axioms InvariantTensorRank.Block.sublevel

#check InvariantTensorRank.Block.grid_point
#print InvariantTensorRank.Block.grid_point
#print axioms InvariantTensorRank.Block.grid_point

#check InvariantTensorRank.Block.grid_estimate
#print InvariantTensorRank.Block.grid_estimate
#print axioms InvariantTensorRank.Block.grid_estimate

#check InvariantTensorRank.Block.profile_le
#print InvariantTensorRank.Block.profile_le
#print axioms InvariantTensorRank.Block.profile_le

#check InvariantTensorRank.Block.choose_block
#print InvariantTensorRank.Block.choose_block
#print axioms InvariantTensorRank.Block.choose_block

#check InvariantTensorRank.Word.toggle
#print InvariantTensorRank.Word.toggle
#print axioms InvariantTensorRank.Word.toggle

#check InvariantTensorRank.Word.diagonal
#print InvariantTensorRank.Word.diagonal
#print axioms InvariantTensorRank.Word.diagonal

#check InvariantTensorRank.Word.low_pinned
#print InvariantTensorRank.Word.low_pinned
#print axioms InvariantTensorRank.Word.low_pinned

#check InvariantTensorRank.Tensor.rows_stable
#print InvariantTensorRank.Tensor.rows_stable
#print axioms InvariantTensorRank.Tensor.rows_stable

#check InvariantTensorRank.Tensor.rows_pinned
#print InvariantTensorRank.Tensor.rows_pinned
#print axioms InvariantTensorRank.Tensor.rows_pinned

#check InvariantTensorRank.Requests.valid
#print InvariantTensorRank.Requests.valid
#print axioms InvariantTensorRank.Requests.valid

#check InvariantTensorRank.Requests.matchesAt
#print InvariantTensorRank.Requests.matchesAt
#print axioms InvariantTensorRank.Requests.matchesAt

#check InvariantTensorRank.Requests.incidence
#print InvariantTensorRank.Requests.incidence
#print axioms InvariantTensorRank.Requests.incidence

#check InvariantTensorRank.Requests.placed_test
#print InvariantTensorRank.Requests.placed_test
#print axioms InvariantTensorRank.Requests.placed_test

#check InvariantTensorRank.Requests.incidence_invariant
#print InvariantTensorRank.Requests.incidence_invariant
#print axioms InvariantTensorRank.Requests.incidence_invariant

#check InvariantTensorRank.Requests.incidence_split
#print InvariantTensorRank.Requests.incidence_split
#print axioms InvariantTensorRank.Requests.incidence_split

#check InvariantTensorRank.Requests.merged
#print InvariantTensorRank.Requests.merged
#print axioms InvariantTensorRank.Requests.merged

#check InvariantTensorRank.Requests.merged_spec
#print InvariantTensorRank.Requests.merged_spec
#print axioms InvariantTensorRank.Requests.merged_spec

#check InvariantTensorRank.Requests.merge_positions
#print InvariantTensorRank.Requests.merge_positions
#print axioms InvariantTensorRank.Requests.merge_positions

#check InvariantTensorRank.Requests.stable_sum
#print InvariantTensorRank.Requests.stable_sum
#print axioms InvariantTensorRank.Requests.stable_sum

#check InvariantTensorRank.Requests.placed_mem
#print InvariantTensorRank.Requests.placed_mem
#print axioms InvariantTensorRank.Requests.placed_mem

#check InvariantTensorRank.Requests.distinct_invariant
#print InvariantTensorRank.Requests.distinct_invariant
#print axioms InvariantTensorRank.Requests.distinct_invariant

#check InvariantTensorRank.Requests.distinct_of_incidence
#print InvariantTensorRank.Requests.distinct_of_incidence
#print axioms InvariantTensorRank.Requests.distinct_of_incidence

#check InvariantTensorRank.Requests.incidence_span
#print InvariantTensorRank.Requests.incidence_span
#print axioms InvariantTensorRank.Requests.incidence_span

#check InvariantTensorRank.wordCount
#print InvariantTensorRank.wordCount
#print axioms InvariantTensorRank.wordCount

#check InvariantTensorRank.wordCount_eq
#print InvariantTensorRank.wordCount_eq
#print axioms InvariantTensorRank.wordCount_eq

#check InvariantTensorRank.pad_apply
#print InvariantTensorRank.pad_apply
#print axioms InvariantTensorRank.pad_apply

#check InvariantTensorRank.pad_cover
#print InvariantTensorRank.pad_cover
#print axioms InvariantTensorRank.pad_cover

#check InvariantTensorRank.pad_sum
#print InvariantTensorRank.pad_sum
#print axioms InvariantTensorRank.pad_sum

#check InvariantTensorRank.word_lower
#print InvariantTensorRank.word_lower
#print axioms InvariantTensorRank.word_lower

#check InvariantTensorRank.ordered_words
#print InvariantTensorRank.ordered_words
#print axioms InvariantTensorRank.ordered_words

#check InvariantTensorRank.word_optimal
#print InvariantTensorRank.word_optimal
#print axioms InvariantTensorRank.word_optimal

#check InvariantTensorRank.rise
#print InvariantTensorRank.rise
#print axioms InvariantTensorRank.rise

#check InvariantTensorRank.taylor_zero
#print InvariantTensorRank.taylor_zero
#print axioms InvariantTensorRank.taylor_zero

#check InvariantTensorRank.jets
#print InvariantTensorRank.jets
#print axioms InvariantTensorRank.jets

#check InvariantTensorRank.mem_jets
#print InvariantTensorRank.mem_jets
#print axioms InvariantTensorRank.mem_jets

#check InvariantTensorRank.jetSize
#print InvariantTensorRank.jetSize
#print axioms InvariantTensorRank.jetSize

#check InvariantTensorRank.jetPower
#print InvariantTensorRank.jetPower
#print axioms InvariantTensorRank.jetPower

#check InvariantTensorRank.jetIdeal
#print InvariantTensorRank.jetIdeal
#print axioms InvariantTensorRank.jetIdeal

#check InvariantTensorRank.jetPower_mem
#print InvariantTensorRank.jetPower_mem
#print axioms InvariantTensorRank.jetPower_mem

#check InvariantTensorRank.jetIdeal_ne_bot
#print InvariantTensorRank.jetIdeal_ne_bot
#print axioms InvariantTensorRank.jetIdeal_ne_bot

#check InvariantTensorRank.jetSize_pos
#print InvariantTensorRank.jetSize_pos
#print axioms InvariantTensorRank.jetSize_pos

#check InvariantTensorRank.rise_apply
#print InvariantTensorRank.rise_apply
#print axioms InvariantTensorRank.rise_apply

#check InvariantTensorRank.size_bound
#print InvariantTensorRank.size_bound
#print axioms InvariantTensorRank.size_bound

#check InvariantTensorRank.jet_control
#print InvariantTensorRank.jet_control
#print axioms InvariantTensorRank.jet_control

#check InvariantTensorRank.finite_ideal
#print InvariantTensorRank.finite_ideal
#print axioms InvariantTensorRank.finite_ideal

#check InvariantTensorRank.jointDegree
#print InvariantTensorRank.jointDegree
#print axioms InvariantTensorRank.jointDegree

#check InvariantTensorRank.joint_mul_X
#print InvariantTensorRank.joint_mul_X
#print axioms InvariantTensorRank.joint_mul_X

#check InvariantTensorRank.joint_monomial
#print InvariantTensorRank.joint_monomial
#print axioms InvariantTensorRank.joint_monomial

#check InvariantTensorRank.joint_of_homogeneous
#print InvariantTensorRank.joint_of_homogeneous
#print axioms InvariantTensorRank.joint_of_homogeneous

#check InvariantTensorRank.homogeneous_taylor
#print InvariantTensorRank.homogeneous_taylor
#print axioms InvariantTensorRank.homogeneous_taylor

#check InvariantTensorRank.layer_small
#print InvariantTensorRank.layer_small
#print axioms InvariantTensorRank.layer_small

#check InvariantTensorRank.layer_cost
#print InvariantTensorRank.layer_cost
#print axioms InvariantTensorRank.layer_cost

#check InvariantTensorRank.stage
#print InvariantTensorRank.stage
#print axioms InvariantTensorRank.stage

#check InvariantTensorRank.common_layers
#print InvariantTensorRank.common_layers
#print axioms InvariantTensorRank.common_layers

#check InvariantTensorRank.Tensor.sum_bound
#print InvariantTensorRank.Tensor.sum_bound
#print axioms InvariantTensorRank.Tensor.sum_bound

#check InvariantTensorRank.Tensor.span_bound
#print InvariantTensorRank.Tensor.span_bound
#print axioms InvariantTensorRank.Tensor.span_bound

#check InvariantTensorRank.Requests.sharing_pos
#print InvariantTensorRank.Requests.sharing_pos
#print axioms InvariantTensorRank.Requests.sharing_pos

#check InvariantTensorRank.Tensor.localTests
#print InvariantTensorRank.Tensor.localTests
#print axioms InvariantTensorRank.Tensor.localTests

#check InvariantTensorRank.Tensor.local_mul
#print InvariantTensorRank.Tensor.local_mul
#print axioms InvariantTensorRank.Tensor.local_mul

#check InvariantTensorRank.Tensor.local_rec
#print InvariantTensorRank.Tensor.local_rec
#print axioms InvariantTensorRank.Tensor.local_rec

#check InvariantTensorRank.Tensor.locality
#print InvariantTensorRank.Tensor.locality
#print axioms InvariantTensorRank.Tensor.locality

#check InvariantTensorRank.Requests.log_errors
#print InvariantTensorRank.Requests.log_errors
#print axioms InvariantTensorRank.Requests.log_errors

#check InvariantTensorRank.Requests.log_cutoff
#print InvariantTensorRank.Requests.log_cutoff
#print axioms InvariantTensorRank.Requests.log_cutoff

#check InvariantTensorRank.mixed_rounding
#print InvariantTensorRank.mixed_rounding
#print axioms InvariantTensorRank.mixed_rounding

#check InvariantTensorRank.Tensor.rank_pointwise_prod
#print InvariantTensorRank.Tensor.rank_pointwise_prod
#print axioms InvariantTensorRank.Tensor.rank_pointwise_prod

#check InvariantTensorRank.Tensor.mixedTerm
#print InvariantTensorRank.Tensor.mixedTerm
#print axioms InvariantTensorRank.Tensor.mixedTerm

#check InvariantTensorRank.Tensor.rank_mixed
#print InvariantTensorRank.Tensor.rank_mixed
#print axioms InvariantTensorRank.Tensor.rank_mixed

#check InvariantTensorRank.Tensor.asymptotic_smul
#print InvariantTensorRank.Tensor.asymptotic_smul
#print axioms InvariantTensorRank.Tensor.asymptotic_smul

#check InvariantTensorRank.Tensor.asymptotic_sum
#print InvariantTensorRank.Tensor.asymptotic_sum
#print axioms InvariantTensorRank.Tensor.asymptotic_sum

#check InvariantTensorRank.Requests.legal_reindex
#print InvariantTensorRank.Requests.legal_reindex
#print axioms InvariantTensorRank.Requests.legal_reindex

#check InvariantTensorRank.Requests.reindex
#print InvariantTensorRank.Requests.reindex
#print axioms InvariantTensorRank.Requests.reindex

#check InvariantTensorRank.Requests.Tickets
#print InvariantTensorRank.Requests.Tickets
#print axioms InvariantTensorRank.Requests.Tickets

#check InvariantTensorRank.Requests.ticket_count
#print InvariantTensorRank.Requests.ticket_count
#print axioms InvariantTensorRank.Requests.ticket_count

#check InvariantTensorRank.Requests.ticket_equiv
#print InvariantTensorRank.Requests.ticket_equiv
#print axioms InvariantTensorRank.Requests.ticket_equiv

#check InvariantTensorRank.Requests.diagram
#print InvariantTensorRank.Requests.diagram
#print axioms InvariantTensorRank.Requests.diagram

#check InvariantTensorRank.Requests.feasible
#print InvariantTensorRank.Requests.feasible
#print axioms InvariantTensorRank.Requests.feasible

#check InvariantTensorRank.Requests.shared_reindex
#print InvariantTensorRank.Requests.shared_reindex
#print axioms InvariantTensorRank.Requests.shared_reindex

#check InvariantTensorRank.Requests.feasible_of_ne
#print InvariantTensorRank.Requests.feasible_of_ne
#print axioms InvariantTensorRank.Requests.feasible_of_ne

#check InvariantTensorRank.Requests.eligible
#print InvariantTensorRank.Requests.eligible
#print axioms InvariantTensorRank.Requests.eligible

#check InvariantTensorRank.Requests.finite_eligible
#print InvariantTensorRank.Requests.finite_eligible
#print axioms InvariantTensorRank.Requests.finite_eligible

#check InvariantTensorRank.Requests.expansion
#print InvariantTensorRank.Requests.expansion
#print axioms InvariantTensorRank.Requests.expansion

#check InvariantTensorRank.finite_over_normal
#print InvariantTensorRank.finite_over_normal
#print axioms InvariantTensorRank.finite_over_normal

#check InvariantTensorRank.affine_normalization
#print InvariantTensorRank.affine_normalization
#print axioms InvariantTensorRank.affine_normalization

#check InvariantTensorRank.rees_fraction
#print InvariantTensorRank.rees_fraction
#print axioms InvariantTensorRank.rees_fraction

#check InvariantTensorRank.rees_normalization
#print InvariantTensorRank.rees_normalization
#print axioms InvariantTensorRank.rees_normalization

#check InvariantTensorRank.Requests.test
#print InvariantTensorRank.Requests.test
#print axioms InvariantTensorRank.Requests.test

#check InvariantTensorRank.Requests.coeff
#print InvariantTensorRank.Requests.coeff
#print axioms InvariantTensorRank.Requests.coeff

#check InvariantTensorRank.Requests.delta
#print InvariantTensorRank.Requests.delta
#print axioms InvariantTensorRank.Requests.delta

#check InvariantTensorRank.Requests.mark
#print InvariantTensorRank.Requests.mark
#print axioms InvariantTensorRank.Requests.mark

#check InvariantTensorRank.Requests.weight
#print InvariantTensorRank.Requests.weight
#print axioms InvariantTensorRank.Requests.weight

#check InvariantTensorRank.Requests.letter
#print InvariantTensorRank.Requests.letter
#print axioms InvariantTensorRank.Requests.letter

#check InvariantTensorRank.Requests.read
#print InvariantTensorRank.Requests.read
#print axioms InvariantTensorRank.Requests.read

#check InvariantTensorRank.Requests.placed
#print InvariantTensorRank.Requests.placed
#print axioms InvariantTensorRank.Requests.placed

#check InvariantTensorRank.Requests.distinct
#print InvariantTensorRank.Requests.distinct
#print axioms InvariantTensorRank.Requests.distinct

#check InvariantTensorRank.Requests.symmetrize
#print InvariantTensorRank.Requests.symmetrize
#print axioms InvariantTensorRank.Requests.symmetrize

#check InvariantTensorRank.Requests.symmetrize_placed
#print InvariantTensorRank.Requests.symmetrize_placed
#print axioms InvariantTensorRank.Requests.symmetrize_placed

#check InvariantTensorRank.Requests.average
#print InvariantTensorRank.Requests.average
#print axioms InvariantTensorRank.Requests.average

#check InvariantTensorRank.Requests.grid_delta
#print InvariantTensorRank.Requests.grid_delta
#print axioms InvariantTensorRank.Requests.grid_delta

#check InvariantTensorRank.Requests.orbit
#print InvariantTensorRank.Requests.orbit
#print axioms InvariantTensorRank.Requests.orbit

#check InvariantTensorRank.nearPrefix
#print InvariantTensorRank.nearPrefix
#print axioms InvariantTensorRank.nearPrefix

#check InvariantTensorRank.initial_card
#print InvariantTensorRank.initial_card
#print axioms InvariantTensorRank.initial_card

#check InvariantTensorRank.ordered_from_layers
#print InvariantTensorRank.ordered_from_layers
#print axioms InvariantTensorRank.ordered_from_layers

#check InvariantTensorRank.decays
#print InvariantTensorRank.decays
#print axioms InvariantTensorRank.decays

#check InvariantTensorRank.diagonal_rate
#print InvariantTensorRank.diagonal_rate
#print axioms InvariantTensorRank.diagonal_rate

#check InvariantTensorRank.ordered_content
#print InvariantTensorRank.ordered_content
#print axioms InvariantTensorRank.ordered_content

#check InvariantTensorRank.box_finrank
#print InvariantTensorRank.box_finrank
#print axioms InvariantTensorRank.box_finrank

#check InvariantTensorRank.packet
#print InvariantTensorRank.packet
#print axioms InvariantTensorRank.packet

#check InvariantTensorRank.packet_finrank
#print InvariantTensorRank.packet_finrank
#print axioms InvariantTensorRank.packet_finrank

#check InvariantTensorRank.packet_le
#print InvariantTensorRank.packet_le
#print axioms InvariantTensorRank.packet_le

#check InvariantTensorRank.packets
#print InvariantTensorRank.packets
#print axioms InvariantTensorRank.packets

#check InvariantTensorRank.packets_le
#print InvariantTensorRank.packets_le
#print axioms InvariantTensorRank.packets_le

#check InvariantTensorRank.finite_packing
#print InvariantTensorRank.finite_packing
#print axioms InvariantTensorRank.finite_packing

#check InvariantTensorRank.Word.pinned
#print InvariantTensorRank.Word.pinned
#print axioms InvariantTensorRank.Word.pinned

#check InvariantTensorRank.Word.act_mul
#print InvariantTensorRank.Word.act_mul
#print axioms InvariantTensorRank.Word.act_mul

#check InvariantTensorRank.Word.perm_fixing
#print InvariantTensorRank.Word.perm_fixing
#print axioms InvariantTensorRank.Word.perm_fixing

#check InvariantTensorRank.Word.pinned_translate
#print InvariantTensorRank.Word.pinned_translate
#print axioms InvariantTensorRank.Word.pinned_translate

#check InvariantTensorRank.Word.pinned_perm_diff
#print InvariantTensorRank.Word.pinned_perm_diff
#print axioms InvariantTensorRank.Word.pinned_perm_diff

#check InvariantTensorRank.Word.pinned_of_diff
#print InvariantTensorRank.Word.pinned_of_diff
#print axioms InvariantTensorRank.Word.pinned_of_diff

#check InvariantTensorRank.Word.stable
#print InvariantTensorRank.Word.stable
#print axioms InvariantTensorRank.Word.stable

#check InvariantTensorRank.Word.differences
#print InvariantTensorRank.Word.differences
#print axioms InvariantTensorRank.Word.differences

#check InvariantTensorRank.pivot_map
#print InvariantTensorRank.pivot_map
#print axioms InvariantTensorRank.pivot_map

#check InvariantTensorRank.stable_span
#print InvariantTensorRank.stable_span
#print axioms InvariantTensorRank.stable_span

#check InvariantTensorRank.fixed_rows
#print InvariantTensorRank.fixed_rows
#print axioms InvariantTensorRank.fixed_rows

#check InvariantTensorRank.Tensor.asymptotic_span
#print InvariantTensorRank.Tensor.asymptotic_span
#print axioms InvariantTensorRank.Tensor.asymptotic_span

#check InvariantTensorRank.append_remainder
#print InvariantTensorRank.append_remainder
#print axioms InvariantTensorRank.append_remainder

#check InvariantTensorRank.fixed_growth
#print InvariantTensorRank.fixed_growth
#print axioms InvariantTensorRank.fixed_growth

#check InvariantTensorRank.point
#print InvariantTensorRank.point
#print axioms InvariantTensorRank.point

#check InvariantTensorRank.Tensor.asymptotic_power
#print InvariantTensorRank.Tensor.asymptotic_power
#print axioms InvariantTensorRank.Tensor.asymptotic_power

#check InvariantTensorRank.Tensor.fixed_power
#print InvariantTensorRank.Tensor.fixed_power
#print axioms InvariantTensorRank.Tensor.fixed_power

#check InvariantTensorRank.fixed_bundle
#print InvariantTensorRank.fixed_bundle
#print axioms InvariantTensorRank.fixed_bundle

#check InvariantTensorRank.uniform_powers
#print InvariantTensorRank.uniform_powers
#print axioms InvariantTensorRank.uniform_powers

#check InvariantTensorRank.Requests.probe
#print InvariantTensorRank.Requests.probe
#print axioms InvariantTensorRank.Requests.probe

#check InvariantTensorRank.Requests.extract
#print InvariantTensorRank.Requests.extract
#print axioms InvariantTensorRank.Requests.extract

#check InvariantTensorRank.Requests.extract_apply
#print InvariantTensorRank.Requests.extract_apply
#print axioms InvariantTensorRank.Requests.extract_apply

#check InvariantTensorRank.Requests.extract_tags
#print InvariantTensorRank.Requests.extract_tags
#print axioms InvariantTensorRank.Requests.extract_tags

#check InvariantTensorRank.Requests.extract_zero
#print InvariantTensorRank.Requests.extract_zero
#print axioms InvariantTensorRank.Requests.extract_zero

#check InvariantTensorRank.Requests.extract_tag_count
#print InvariantTensorRank.Requests.extract_tag_count
#print axioms InvariantTensorRank.Requests.extract_tag_count

#check InvariantTensorRank.Requests.extract_main
#print InvariantTensorRank.Requests.extract_main
#print axioms InvariantTensorRank.Requests.extract_main

#check InvariantTensorRank.Tensor.productInvariant
#print InvariantTensorRank.Tensor.productInvariant
#print axioms InvariantTensorRank.Tensor.productInvariant

#check InvariantTensorRank.Tensor.grouped
#print InvariantTensorRank.Tensor.grouped
#print axioms InvariantTensorRank.Tensor.grouped

#check InvariantTensorRank.Tensor.grouped_invariant
#print InvariantTensorRank.Tensor.grouped_invariant
#print axioms InvariantTensorRank.Tensor.grouped_invariant

#check InvariantTensorRank.Tensor.rank_grouped
#print InvariantTensorRank.Tensor.rank_grouped
#print axioms InvariantTensorRank.Tensor.rank_grouped

#check InvariantTensorRank.Tensor.residual_card
#print InvariantTensorRank.Tensor.residual_card
#print axioms InvariantTensorRank.Tensor.residual_card

#check InvariantTensorRank.uniform_constant
#print InvariantTensorRank.uniform_constant
#print axioms InvariantTensorRank.uniform_constant

#check InvariantTensorRank.product_control
#print InvariantTensorRank.product_control
#print axioms InvariantTensorRank.product_control

#check InvariantTensorRank.products
#print InvariantTensorRank.products
#print axioms InvariantTensorRank.products

#check InvariantTensorRank.homogeneous_products
#print InvariantTensorRank.homogeneous_products
#print axioms InvariantTensorRank.homogeneous_products

#check InvariantTensorRank.residual_bound
#print InvariantTensorRank.residual_bound
#print axioms InvariantTensorRank.residual_bound

#check InvariantTensorRank.finite_products
#print InvariantTensorRank.finite_products
#print axioms InvariantTensorRank.finite_products

#check InvariantTensorRank.rational_rows
#print InvariantTensorRank.rational_rows
#print axioms InvariantTensorRank.rational_rows

#check InvariantTensorRank.Tensor.positions
#print InvariantTensorRank.Tensor.positions
#print axioms InvariantTensorRank.Tensor.positions

#check InvariantTensorRank.Tensor.entries
#print InvariantTensorRank.Tensor.entries
#print axioms InvariantTensorRank.Tensor.entries

#check InvariantTensorRank.Tensor.invariant_table
#print InvariantTensorRank.Tensor.invariant_table
#print axioms InvariantTensorRank.Tensor.invariant_table

#check InvariantTensorRank.Tensor.table_entries
#print InvariantTensorRank.Tensor.table_entries
#print axioms InvariantTensorRank.Tensor.table_entries

#check InvariantTensorRank.integral_of_bounded
#print InvariantTensorRank.integral_of_bounded
#print axioms InvariantTensorRank.integral_of_bounded

#check InvariantTensorRank.rees_integral
#print InvariantTensorRank.rees_integral
#print axioms InvariantTensorRank.rees_integral

#check InvariantTensorRank.uniform_loss
#print InvariantTensorRank.uniform_loss
#print axioms InvariantTensorRank.uniform_loss

#check InvariantTensorRank.relative
#print InvariantTensorRank.relative
#print axioms InvariantTensorRank.relative

#check InvariantTensorRank.relative_subspaces
#print InvariantTensorRank.relative_subspaces
#print axioms InvariantTensorRank.relative_subspaces

#check InvariantTensorRank.Tensor.localMap
#print InvariantTensorRank.Tensor.localMap
#print axioms InvariantTensorRank.Tensor.localMap

#check InvariantTensorRank.Tensor.localMap_rank
#print InvariantTensorRank.Tensor.localMap_rank
#print axioms InvariantTensorRank.Tensor.localMap_rank

#check InvariantTensorRank.Tensor.power_localMap
#print InvariantTensorRank.Tensor.power_localMap
#print axioms InvariantTensorRank.Tensor.power_localMap

#check InvariantTensorRank.Tensor.localMap_asymptotic
#print InvariantTensorRank.Tensor.localMap_asymptotic
#print axioms InvariantTensorRank.Tensor.localMap_asymptotic

#check InvariantTensorRank.Tensor.localMap_comp
#print InvariantTensorRank.Tensor.localMap_comp
#print axioms InvariantTensorRank.Tensor.localMap_comp

#check InvariantTensorRank.Tensor.induce
#print InvariantTensorRank.Tensor.induce
#print axioms InvariantTensorRank.Tensor.induce

#check InvariantTensorRank.Tensor.induce_comp
#print InvariantTensorRank.Tensor.induce_comp
#print axioms InvariantTensorRank.Tensor.induce_comp

#check InvariantTensorRank.Tensor.induce_id
#print InvariantTensorRank.Tensor.induce_id
#print axioms InvariantTensorRank.Tensor.induce_id

#check InvariantTensorRank.Tensor.embedding
#print InvariantTensorRank.Tensor.embedding
#print axioms InvariantTensorRank.Tensor.embedding

#check InvariantTensorRank.cardinal_of_samples
#print InvariantTensorRank.cardinal_of_samples
#print axioms InvariantTensorRank.cardinal_of_samples

#check InvariantTensorRank.Tensor.row
#print InvariantTensorRank.Tensor.row
#print axioms InvariantTensorRank.Tensor.row

#check InvariantTensorRank.Tensor.rows
#print InvariantTensorRank.Tensor.rows
#print axioms InvariantTensorRank.Tensor.rows

#check InvariantTensorRank.Tensor.rows_rank
#print InvariantTensorRank.Tensor.rows_rank
#print axioms InvariantTensorRank.Tensor.rows_rank

#check InvariantTensorRank.Tensor.power_rows
#print InvariantTensorRank.Tensor.power_rows
#print axioms InvariantTensorRank.Tensor.power_rows

#check InvariantTensorRank.Tensor.rows_asymptotic
#print InvariantTensorRank.Tensor.rows_asymptotic
#print axioms InvariantTensorRank.Tensor.rows_asymptotic

#check InvariantTensorRank.detects
#print InvariantTensorRank.detects
#print axioms InvariantTensorRank.detects

#check InvariantTensorRank.window_selection
#print InvariantTensorRank.window_selection
#print axioms InvariantTensorRank.window_selection

#check InvariantTensorRank.finite_tests
#print InvariantTensorRank.finite_tests
#print axioms InvariantTensorRank.finite_tests

#check InvariantTensorRank.homogeneous_tests
#print InvariantTensorRank.homogeneous_tests
#print axioms InvariantTensorRank.homogeneous_tests

#check InvariantTensorRank.short_independent
#print InvariantTensorRank.short_independent
#print axioms InvariantTensorRank.short_independent

#check InvariantTensorRank.bounded_constant
#print InvariantTensorRank.bounded_constant
#print axioms InvariantTensorRank.bounded_constant

#check InvariantTensorRank.Requests.ordinary
#print InvariantTensorRank.Requests.ordinary
#print axioms InvariantTensorRank.Requests.ordinary

#check InvariantTensorRank.Requests.topBit
#print InvariantTensorRank.Requests.topBit
#print axioms InvariantTensorRank.Requests.topBit

#check InvariantTensorRank.Requests.permitted
#print InvariantTensorRank.Requests.permitted
#print axioms InvariantTensorRank.Requests.permitted

#check InvariantTensorRank.Requests.sign
#print InvariantTensorRank.Requests.sign
#print axioms InvariantTensorRank.Requests.sign

#check InvariantTensorRank.Requests.atom
#print InvariantTensorRank.Requests.atom
#print axioms InvariantTensorRank.Requests.atom

#check InvariantTensorRank.Requests.mass
#print InvariantTensorRank.Requests.mass
#print axioms InvariantTensorRank.Requests.mass

#check InvariantTensorRank.Requests.atom_top
#print InvariantTensorRank.Requests.atom_top
#print axioms InvariantTensorRank.Requests.atom_top

#check InvariantTensorRank.Requests.flip
#print InvariantTensorRank.Requests.flip
#print axioms InvariantTensorRank.Requests.flip

#check InvariantTensorRank.Requests.flip_flip
#print InvariantTensorRank.Requests.flip_flip
#print axioms InvariantTensorRank.Requests.flip_flip

#check InvariantTensorRank.Requests.prod_neg_one
#print InvariantTensorRank.Requests.prod_neg_one
#print axioms InvariantTensorRank.Requests.prod_neg_one

#check InvariantTensorRank.Requests.sign_flip
#print InvariantTensorRank.Requests.sign_flip
#print axioms InvariantTensorRank.Requests.sign_flip

#check InvariantTensorRank.Requests.permit_flip
#print InvariantTensorRank.Requests.permit_flip
#print axioms InvariantTensorRank.Requests.permit_flip

#check InvariantTensorRank.Requests.atom_flip
#print InvariantTensorRank.Requests.atom_flip
#print axioms InvariantTensorRank.Requests.atom_flip

#check InvariantTensorRank.Requests.switch
#print InvariantTensorRank.Requests.switch
#print axioms InvariantTensorRank.Requests.switch

#check InvariantTensorRank.Requests.switch_involution
#print InvariantTensorRank.Requests.switch_involution
#print axioms InvariantTensorRank.Requests.switch_involution

#check InvariantTensorRank.Requests.mass_switch
#print InvariantTensorRank.Requests.mass_switch
#print axioms InvariantTensorRank.Requests.mass_switch

#check InvariantTensorRank.simplex
#print InvariantTensorRank.simplex
#print axioms InvariantTensorRank.simplex

#check InvariantTensorRank.simplexFinite
#print InvariantTensorRank.simplexFinite
#print axioms InvariantTensorRank.simplexFinite

#check InvariantTensorRank.simplex_pos
#print InvariantTensorRank.simplex_pos
#print axioms InvariantTensorRank.simplex_pos

#check InvariantTensorRank.simplex_bound
#print InvariantTensorRank.simplex_bound
#print axioms InvariantTensorRank.simplex_bound

#check InvariantTensorRank.Requests.legal
#print InvariantTensorRank.Requests.legal
#print axioms InvariantTensorRank.Requests.legal

#check InvariantTensorRank.Requests.incidence_sum
#print InvariantTensorRank.Requests.incidence_sum
#print axioms InvariantTensorRank.Requests.incidence_sum

#check InvariantTensorRank.Requests.target
#print InvariantTensorRank.Requests.target
#print axioms InvariantTensorRank.Requests.target

#check InvariantTensorRank.Requests.target_card
#print InvariantTensorRank.Requests.target_card
#print axioms InvariantTensorRank.Requests.target_card

#check InvariantTensorRank.Requests.occupied
#print InvariantTensorRank.Requests.occupied
#print axioms InvariantTensorRank.Requests.occupied

#check InvariantTensorRank.Requests.legal_remove
#print InvariantTensorRank.Requests.legal_remove
#print axioms InvariantTensorRank.Requests.legal_remove

#check InvariantTensorRank.Requests.available
#print InvariantTensorRank.Requests.available
#print axioms InvariantTensorRank.Requests.available

#check InvariantTensorRank.Requests.singleton
#print InvariantTensorRank.Requests.singleton
#print axioms InvariantTensorRank.Requests.singleton

#check InvariantTensorRank.Requests.shared
#print InvariantTensorRank.Requests.shared
#print axioms InvariantTensorRank.Requests.shared

#check InvariantTensorRank.Requests.eliminate
#print InvariantTensorRank.Requests.eliminate
#print axioms InvariantTensorRank.Requests.eliminate

#check InvariantTensorRank.Requests.shared_span
#print InvariantTensorRank.Requests.shared_span
#print axioms InvariantTensorRank.Requests.shared_span

#check InvariantTensorRank.layerSize
#print InvariantTensorRank.layerSize
#print axioms InvariantTensorRank.layerSize

#check InvariantTensorRank.smallSet
#print InvariantTensorRank.smallSet
#print axioms InvariantTensorRank.smallSet

#check InvariantTensorRank.small_dimension
#print InvariantTensorRank.small_dimension
#print axioms InvariantTensorRank.small_dimension

#check InvariantTensorRank.small_specialize
#print InvariantTensorRank.small_specialize
#print axioms InvariantTensorRank.small_specialize

#check InvariantTensorRank.small_rows
#print InvariantTensorRank.small_rows
#print axioms InvariantTensorRank.small_rows

#check InvariantTensorRank.Requests.cost
#print InvariantTensorRank.Requests.cost
#print axioms InvariantTensorRank.Requests.cost

#check InvariantTensorRank.Requests.expanded_rank
#print InvariantTensorRank.Requests.expanded_rank
#print axioms InvariantTensorRank.Requests.expanded_rank

#check InvariantTensorRank.Requests.sparse
#print InvariantTensorRank.Requests.sparse
#print axioms InvariantTensorRank.Requests.sparse

#check InvariantTensorRank.Tensor.specialize
#print InvariantTensorRank.Tensor.specialize
#print axioms InvariantTensorRank.Tensor.specialize

#check InvariantTensorRank.Tensor.sublevel_subalgebra
#print InvariantTensorRank.Tensor.sublevel_subalgebra
#print axioms InvariantTensorRank.Tensor.sublevel_subalgebra

#check InvariantTensorRank.Tensor.specialize_equation
#print InvariantTensorRank.Tensor.specialize_equation
#print axioms InvariantTensorRank.Tensor.specialize_equation

#check InvariantTensorRank.Requests.support_card
#print InvariantTensorRank.Requests.support_card
#print axioms InvariantTensorRank.Requests.support_card

#check InvariantTensorRank.Requests.empty_diagram
#print InvariantTensorRank.Requests.empty_diagram
#print axioms InvariantTensorRank.Requests.empty_diagram

#check InvariantTensorRank.Requests.empty_rank
#print InvariantTensorRank.Requests.empty_rank
#print axioms InvariantTensorRank.Requests.empty_rank

#check InvariantTensorRank.Requests.network_volume
#print InvariantTensorRank.Requests.network_volume
#print axioms InvariantTensorRank.Requests.network_volume

#check InvariantTensorRank.Requests.Tag
#print InvariantTensorRank.Requests.Tag
#print axioms InvariantTensorRank.Requests.Tag

#check InvariantTensorRank.Requests.tag
#print InvariantTensorRank.Requests.tag
#print axioms InvariantTensorRank.Requests.tag

#check InvariantTensorRank.Requests.pointAt
#print InvariantTensorRank.Requests.pointAt
#print axioms InvariantTensorRank.Requests.pointAt

#check InvariantTensorRank.Requests.tag_at
#print InvariantTensorRank.Requests.tag_at
#print axioms InvariantTensorRank.Requests.tag_at

#check InvariantTensorRank.Requests.required
#print InvariantTensorRank.Requests.required
#print axioms InvariantTensorRank.Requests.required

#check InvariantTensorRank.Requests.required_at
#print InvariantTensorRank.Requests.required_at
#print axioms InvariantTensorRank.Requests.required_at

#check InvariantTensorRank.Requests.forced_point
#print InvariantTensorRank.Requests.forced_point
#print axioms InvariantTensorRank.Requests.forced_point

#check InvariantTensorRank.Requests.compatible
#print InvariantTensorRank.Requests.compatible
#print axioms InvariantTensorRank.Requests.compatible

#check InvariantTensorRank.Requests.agree
#print InvariantTensorRank.Requests.agree
#print axioms InvariantTensorRank.Requests.agree

#check InvariantTensorRank.Requests.tag_of_legal
#print InvariantTensorRank.Requests.tag_of_legal
#print axioms InvariantTensorRank.Requests.tag_of_legal

#check InvariantTensorRank.Requests.legal_of_tag
#print InvariantTensorRank.Requests.legal_of_tag
#print axioms InvariantTensorRank.Requests.legal_of_tag

#check InvariantTensorRank.Requests.incidence_tags
#print InvariantTensorRank.Requests.incidence_tags
#print axioms InvariantTensorRank.Requests.incidence_tags

#check InvariantTensorRank.taylor
#print InvariantTensorRank.taylor
#print axioms InvariantTensorRank.taylor

#check InvariantTensorRank.line
#print InvariantTensorRank.line
#print axioms InvariantTensorRank.line

#check InvariantTensorRank.line_zero
#print InvariantTensorRank.line_zero
#print axioms InvariantTensorRank.line_zero

#check InvariantTensorRank.line_one
#print InvariantTensorRank.line_one
#print axioms InvariantTensorRank.line_one

#check InvariantTensorRank.line_taylor
#print InvariantTensorRank.line_taylor
#print axioms InvariantTensorRank.line_taylor

#check InvariantTensorRank.degree_line
#print InvariantTensorRank.degree_line
#print axioms InvariantTensorRank.degree_line

#check InvariantTensorRank.Test
#print InvariantTensorRank.Test
#print axioms InvariantTensorRank.Test

#check InvariantTensorRank.Test.constant
#print InvariantTensorRank.Test.constant
#print axioms InvariantTensorRank.Test.constant

#check InvariantTensorRank.Test.weight
#print InvariantTensorRank.Test.weight
#print axioms InvariantTensorRank.Test.weight

#check InvariantTensorRank.Test.weight_le
#print InvariantTensorRank.Test.weight_le
#print axioms InvariantTensorRank.Test.weight_le

#check InvariantTensorRank.Test.le_weight
#print InvariantTensorRank.Test.le_weight
#print axioms InvariantTensorRank.Test.le_weight

#check InvariantTensorRank.Test.weight_mul
#print InvariantTensorRank.Test.weight_mul
#print axioms InvariantTensorRank.Test.weight_mul

#check InvariantTensorRank.Test.weight_pow
#print InvariantTensorRank.Test.weight_pow
#print axioms InvariantTensorRank.Test.weight_pow

#check InvariantTensorRank.Test.weight_lower
#print InvariantTensorRank.Test.weight_lower
#print axioms InvariantTensorRank.Test.weight_lower

#check InvariantTensorRank.Test.term_weight
#print InvariantTensorRank.Test.term_weight
#print axioms InvariantTensorRank.Test.term_weight

#check InvariantTensorRank.Test.controls
#print InvariantTensorRank.Test.controls
#print axioms InvariantTensorRank.Test.controls

#check InvariantTensorRank.Test.weight_upper
#print InvariantTensorRank.Test.weight_upper
#print axioms InvariantTensorRank.Test.weight_upper

#check InvariantTensorRank.Test.ball
#print InvariantTensorRank.Test.ball
#print axioms InvariantTensorRank.Test.ball

#check InvariantTensorRank.Tensor.Decomposes
#print InvariantTensorRank.Tensor.Decomposes
#print axioms InvariantTensorRank.Tensor.Decomposes

#check InvariantTensorRank.Tensor.of_family
#print InvariantTensorRank.Tensor.of_family
#print axioms InvariantTensorRank.Tensor.of_family

#check InvariantTensorRank.Tensor.coordinates
#print InvariantTensorRank.Tensor.coordinates
#print axioms InvariantTensorRank.Tensor.coordinates

#check InvariantTensorRank.Tensor.rank
#print InvariantTensorRank.Tensor.rank
#print axioms InvariantTensorRank.Tensor.rank

#check InvariantTensorRank.Tensor.rank_spec
#print InvariantTensorRank.Tensor.rank_spec
#print axioms InvariantTensorRank.Tensor.rank_spec

#check InvariantTensorRank.Tensor.rank_le
#print InvariantTensorRank.Tensor.rank_le
#print axioms InvariantTensorRank.Tensor.rank_le

#check InvariantTensorRank.Tensor.rank_le_card
#print InvariantTensorRank.Tensor.rank_le_card
#print axioms InvariantTensorRank.Tensor.rank_le_card

#check InvariantTensorRank.Tensor.rank_zero_iff
#print InvariantTensorRank.Tensor.rank_zero_iff
#print axioms InvariantTensorRank.Tensor.rank_zero_iff

#check InvariantTensorRank.Tensor.rank_smul
#print InvariantTensorRank.Tensor.rank_smul
#print axioms InvariantTensorRank.Tensor.rank_smul

#check InvariantTensorRank.Tensor.rank_add
#print InvariantTensorRank.Tensor.rank_add
#print axioms InvariantTensorRank.Tensor.rank_add

#check InvariantTensorRank.Tensor.pull
#print InvariantTensorRank.Tensor.pull
#print axioms InvariantTensorRank.Tensor.pull

#check InvariantTensorRank.Tensor.rank_pull
#print InvariantTensorRank.Tensor.rank_pull
#print axioms InvariantTensorRank.Tensor.rank_pull

#check InvariantTensorRank.Tensor.box
#print InvariantTensorRank.Tensor.box
#print axioms InvariantTensorRank.Tensor.box

#check InvariantTensorRank.Tensor.rank_box
#print InvariantTensorRank.Tensor.rank_box
#print axioms InvariantTensorRank.Tensor.rank_box

#check InvariantTensorRank.Tensor.power
#print InvariantTensorRank.Tensor.power
#print axioms InvariantTensorRank.Tensor.power

#check InvariantTensorRank.Tensor.rank_power
#print InvariantTensorRank.Tensor.rank_power
#print axioms InvariantTensorRank.Tensor.rank_power

#check InvariantTensorRank.Tensor.rank_power_add
#print InvariantTensorRank.Tensor.rank_power_add
#print axioms InvariantTensorRank.Tensor.rank_power_add

#check InvariantTensorRank.Block.jet_growth
#print InvariantTensorRank.Block.jet_growth
#print axioms InvariantTensorRank.Block.jet_growth

#check InvariantTensorRank.Block.jet_powers
#print InvariantTensorRank.Block.jet_powers
#print axioms InvariantTensorRank.Block.jet_powers

#check InvariantTensorRank.Block.jet_common
#print InvariantTensorRank.Block.jet_common
#print axioms InvariantTensorRank.Block.jet_common

#check InvariantTensorRank.Block.grouped_cost
#print InvariantTensorRank.Block.grouped_cost
#print axioms InvariantTensorRank.Block.grouped_cost

#check InvariantTensorRank.Block.grouped_products
#print InvariantTensorRank.Block.grouped_products
#print axioms InvariantTensorRank.Block.grouped_products

#check InvariantTensorRank.Block.growth_bound
#print InvariantTensorRank.Block.growth_bound
#print axioms InvariantTensorRank.Block.growth_bound

#check InvariantTensorRank.Block.family_bound
#print InvariantTensorRank.Block.family_bound
#print axioms InvariantTensorRank.Block.family_bound

#check InvariantTensorRank.translation_zero
#print InvariantTensorRank.translation_zero
#print axioms InvariantTensorRank.translation_zero

#check InvariantTensorRank.top_translation
#print InvariantTensorRank.top_translation
#print axioms InvariantTensorRank.top_translation

#check InvariantTensorRank.Test.wide
#print InvariantTensorRank.Test.wide
#print axioms InvariantTensorRank.Test.wide

#check InvariantTensorRank.Test.wide_le
#print InvariantTensorRank.Test.wide_le
#print axioms InvariantTensorRank.Test.wide_le

#check InvariantTensorRank.Test.le_wide
#print InvariantTensorRank.Test.le_wide
#print axioms InvariantTensorRank.Test.le_wide

#check InvariantTensorRank.Test.top_bound
#print InvariantTensorRank.Test.top_bound
#print axioms InvariantTensorRank.Test.top_bound

#check InvariantTensorRank.Test.wide_upper
#print InvariantTensorRank.Test.wide_upper
#print axioms InvariantTensorRank.Test.wide_upper

#check InvariantTensorRank.Test.wideBall
#print InvariantTensorRank.Test.wideBall
#print axioms InvariantTensorRank.Test.wideBall

#check InvariantTensorRank.profile_choose
#print InvariantTensorRank.profile_choose
#print axioms InvariantTensorRank.profile_choose

#check InvariantTensorRank.profile_small
#print InvariantTensorRank.profile_small
#print axioms InvariantTensorRank.profile_small

#check InvariantTensorRank.uniform
#print InvariantTensorRank.uniform
#print axioms InvariantTensorRank.uniform

#check InvariantTensorRank.Requests.unlabelledCount
#print InvariantTensorRank.Requests.unlabelledCount
#print axioms InvariantTensorRank.Requests.unlabelledCount

#check InvariantTensorRank.Requests.unlabelled
#print InvariantTensorRank.Requests.unlabelled
#print axioms InvariantTensorRank.Requests.unlabelled

#check InvariantTensorRank.Requests.unlabelled_count
#print InvariantTensorRank.Requests.unlabelled_count
#print axioms InvariantTensorRank.Requests.unlabelled_count

#check InvariantTensorRank.Requests.diagram_eq_factor
#print InvariantTensorRank.Requests.diagram_eq_factor
#print axioms InvariantTensorRank.Requests.diagram_eq_factor

#check InvariantTensorRank.Requests.signedCount
#print InvariantTensorRank.Requests.signedCount
#print axioms InvariantTensorRank.Requests.signedCount

#check InvariantTensorRank.Requests.signed_cast
#print InvariantTensorRank.Requests.signed_cast
#print axioms InvariantTensorRank.Requests.signed_cast

#check InvariantTensorRank.Requests.unlabelled_extract
#print InvariantTensorRank.Requests.unlabelled_extract
#print axioms InvariantTensorRank.Requests.unlabelled_extract

#check InvariantTensorRank.Requests.unlabelled_zero
#print InvariantTensorRank.Requests.unlabelled_zero
#print axioms InvariantTensorRank.Requests.unlabelled_zero

#check InvariantTensorRank.Requests.unlabelled_invariant
#print InvariantTensorRank.Requests.unlabelled_invariant
#print axioms InvariantTensorRank.Requests.unlabelled_invariant

#check InvariantTensorRank.Requests.unlabelled_maximal
#print InvariantTensorRank.Requests.unlabelled_maximal
#print axioms InvariantTensorRank.Requests.unlabelled_maximal

#check InvariantTensorRank.Requests.unlabelled_lower
#print InvariantTensorRank.Requests.unlabelled_lower
#print axioms InvariantTensorRank.Requests.unlabelled_lower

#check InvariantTensorRank.Requests.unlabelled_independent
#print InvariantTensorRank.Requests.unlabelled_independent
#print axioms InvariantTensorRank.Requests.unlabelled_independent

#check InvariantTensorRank.Requests.unlabelled_asymptotic
#print InvariantTensorRank.Requests.unlabelled_asymptotic
#print axioms InvariantTensorRank.Requests.unlabelled_asymptotic

#check InvariantTensorRank.Requests.unlabelled_rank_envelope
#print InvariantTensorRank.Requests.unlabelled_rank_envelope
#print axioms InvariantTensorRank.Requests.unlabelled_rank_envelope

#check InvariantTensorRank.Requests.unlabelled_asymptotic_envelope
#print InvariantTensorRank.Requests.unlabelled_asymptotic_envelope
#print axioms InvariantTensorRank.Requests.unlabelled_asymptotic_envelope

#check InvariantTensorRank.Requests.unlabelled_profile
#print InvariantTensorRank.Requests.unlabelled_profile
#print axioms InvariantTensorRank.Requests.unlabelled_profile

#check InvariantTensorRank.Requests.highDigit
#print InvariantTensorRank.Requests.highDigit
#print axioms InvariantTensorRank.Requests.highDigit

#check InvariantTensorRank.Requests.digitOrder
#print InvariantTensorRank.Requests.digitOrder
#print axioms InvariantTensorRank.Requests.digitOrder

#check InvariantTensorRank.Requests.lowDigit
#print InvariantTensorRank.Requests.lowDigit
#print axioms InvariantTensorRank.Requests.lowDigit

#check InvariantTensorRank.Requests.digits_spec
#print InvariantTensorRank.Requests.digits_spec
#print axioms InvariantTensorRank.Requests.digits_spec

#check InvariantTensorRank.Requests.digits_inj
#print InvariantTensorRank.Requests.digits_inj
#print axioms InvariantTensorRank.Requests.digits_inj

#check InvariantTensorRank.Requests.digitFits
#print InvariantTensorRank.Requests.digitFits
#print axioms InvariantTensorRank.Requests.digitFits

#check InvariantTensorRank.Requests.digitCode
#print InvariantTensorRank.Requests.digitCode
#print axioms InvariantTensorRank.Requests.digitCode

#check InvariantTensorRank.Requests.digitCode_injective
#print InvariantTensorRank.Requests.digitCode_injective
#print axioms InvariantTensorRank.Requests.digitCode_injective

#check InvariantTensorRank.Requests.digitFits_iff
#print InvariantTensorRank.Requests.digitFits_iff
#print axioms InvariantTensorRank.Requests.digitFits_iff

#check InvariantTensorRank.Requests.digitFits_code
#print InvariantTensorRank.Requests.digitFits_code
#print axioms InvariantTensorRank.Requests.digitFits_code

#check InvariantTensorRank.Requests.digitMap
#print InvariantTensorRank.Requests.digitMap
#print axioms InvariantTensorRank.Requests.digitMap

#check InvariantTensorRank.Requests.digitFits_view
#print InvariantTensorRank.Requests.digitFits_view
#print axioms InvariantTensorRank.Requests.digitFits_view

#check InvariantTensorRank.Requests.digit_broadcast_map
#print InvariantTensorRank.Requests.digit_broadcast_map
#print axioms InvariantTensorRank.Requests.digit_broadcast_map

#check InvariantTensorRank.Requests.unlabelled_encode
#print InvariantTensorRank.Requests.unlabelled_encode
#print axioms InvariantTensorRank.Requests.unlabelled_encode

#check InvariantTensorRank.Requests.unlabelled_rank
#print InvariantTensorRank.Requests.unlabelled_rank
#print axioms InvariantTensorRank.Requests.unlabelled_rank

#check InvariantTensorRank.weighted
#print InvariantTensorRank.weighted
#print axioms InvariantTensorRank.weighted

#check InvariantTensorRank.le_weighted
#print InvariantTensorRank.le_weighted
#print axioms InvariantTensorRank.le_weighted

#check InvariantTensorRank.weighted_le
#print InvariantTensorRank.weighted_le
#print axioms InvariantTensorRank.weighted_le

#check InvariantTensorRank.weighted_min
#print InvariantTensorRank.weighted_min
#print axioms InvariantTensorRank.weighted_min

#check InvariantTensorRank.weighted_C
#print InvariantTensorRank.weighted_C
#print axioms InvariantTensorRank.weighted_C

#check InvariantTensorRank.weighted_add
#print InvariantTensorRank.weighted_add
#print axioms InvariantTensorRank.weighted_add

#check InvariantTensorRank.weighted_mul
#print InvariantTensorRank.weighted_mul
#print axioms InvariantTensorRank.weighted_mul

#check InvariantTensorRank.weightedValuation
#print InvariantTensorRank.weightedValuation
#print axioms InvariantTensorRank.weightedValuation

#check InvariantTensorRank.Witness.curve
#print InvariantTensorRank.Witness.curve
#print axioms InvariantTensorRank.Witness.curve

#check InvariantTensorRank.Witness.table
#print InvariantTensorRank.Witness.table
#print axioms InvariantTensorRank.Witness.table

#check InvariantTensorRank.Witness.curve_rank
#print InvariantTensorRank.Witness.curve_rank
#print axioms InvariantTensorRank.Witness.curve_rank

#check InvariantTensorRank.Witness.curve_limit
#print InvariantTensorRank.Witness.curve_limit
#print axioms InvariantTensorRank.Witness.curve_limit

#check InvariantTensorRank.Witness.curve_flat
#print InvariantTensorRank.Witness.curve_flat
#print axioms InvariantTensorRank.Witness.curve_flat

#check InvariantTensorRank.Witness.no_pair
#print InvariantTensorRank.Witness.no_pair
#print axioms InvariantTensorRank.Witness.no_pair

#check InvariantTensorRank.Witness.ordinary
#print InvariantTensorRank.Witness.ordinary
#print axioms InvariantTensorRank.Witness.ordinary

#check InvariantTensorRank.Witness.interpolated
#print InvariantTensorRank.Witness.interpolated
#print axioms InvariantTensorRank.Witness.interpolated

#check InvariantTensorRank.Witness.limit_rank
#print InvariantTensorRank.Witness.limit_rank
#print axioms InvariantTensorRank.Witness.limit_rank

#check InvariantTensorRank.Witness.words
#print InvariantTensorRank.Witness.words
#print axioms InvariantTensorRank.Witness.words

#check InvariantTensorRank.Witness.word_witness
#print InvariantTensorRank.Witness.word_witness
#print axioms InvariantTensorRank.Witness.word_witness

#check InvariantTensorRank.Word.profile
#print InvariantTensorRank.Word.profile
#print axioms InvariantTensorRank.Word.profile

#check InvariantTensorRank.Word.profile_surjective
#print InvariantTensorRank.Word.profile_surjective
#print axioms InvariantTensorRank.Word.profile_surjective

#check InvariantTensorRank.Word.rep
#print InvariantTensorRank.Word.rep
#print axioms InvariantTensorRank.Word.rep

#check InvariantTensorRank.Word.profile_rep
#print InvariantTensorRank.Word.profile_rep
#print axioms InvariantTensorRank.Word.profile_rep

#check InvariantTensorRank.Word.profile_perm
#print InvariantTensorRank.Word.profile_perm
#print axioms InvariantTensorRank.Word.profile_perm

#check InvariantTensorRank.Word.perm_of_profile
#print InvariantTensorRank.Word.perm_of_profile
#print axioms InvariantTensorRank.Word.perm_of_profile

#check InvariantTensorRank.Word.profile_card
#print InvariantTensorRank.Word.profile_card
#print axioms InvariantTensorRank.Word.profile_card

#check InvariantTensorRank.Requests.common_base
#print InvariantTensorRank.Requests.common_base
#print axioms InvariantTensorRank.Requests.common_base

#check InvariantTensorRank.Requests.largest_width
#print InvariantTensorRank.Requests.largest_width
#print axioms InvariantTensorRank.Requests.largest_width

#check InvariantTensorRank.Requests.widthCost
#print InvariantTensorRank.Requests.widthCost
#print axioms InvariantTensorRank.Requests.widthCost

#check InvariantTensorRank.Requests.widthCost_pos
#print InvariantTensorRank.Requests.widthCost_pos
#print axioms InvariantTensorRank.Requests.widthCost_pos

#check InvariantTensorRank.Requests.width_legs
#print InvariantTensorRank.Requests.width_legs
#print axioms InvariantTensorRank.Requests.width_legs

#check InvariantTensorRank.Requests.unlabelled_log
#print InvariantTensorRank.Requests.unlabelled_log
#print axioms InvariantTensorRank.Requests.unlabelled_log

#check InvariantTensorRank.Requests.unlabelled_cutoff
#print InvariantTensorRank.Requests.unlabelled_cutoff
#print axioms InvariantTensorRank.Requests.unlabelled_cutoff

#check InvariantTensorRank.Requests.unlabelled_limits
#print InvariantTensorRank.Requests.unlabelled_limits
#print axioms InvariantTensorRank.Requests.unlabelled_limits

#check InvariantTensorRank.prefix_coordinates
#print InvariantTensorRank.prefix_coordinates
#print axioms InvariantTensorRank.prefix_coordinates

#check InvariantTensorRank.Balanced.weight
#print InvariantTensorRank.Balanced.weight
#print axioms InvariantTensorRank.Balanced.weight

#check InvariantTensorRank.Balanced.weight_iff
#print InvariantTensorRank.Balanced.weight_iff
#print axioms InvariantTensorRank.Balanced.weight_iff

#check InvariantTensorRank.Balanced.Part
#print InvariantTensorRank.Balanced.Part
#print axioms InvariantTensorRank.Balanced.Part

#check InvariantTensorRank.Balanced.positions
#print InvariantTensorRank.Balanced.positions
#print axioms InvariantTensorRank.Balanced.positions

#check InvariantTensorRank.Balanced.tripartition
#print InvariantTensorRank.Balanced.tripartition
#print axioms InvariantTensorRank.Balanced.tripartition

#check InvariantTensorRank.Balanced.onWords
#print InvariantTensorRank.Balanced.onWords
#print axioms InvariantTensorRank.Balanced.onWords

#check InvariantTensorRank.Balanced.invariant
#print InvariantTensorRank.Balanced.invariant
#print axioms InvariantTensorRank.Balanced.invariant

#check InvariantTensorRank.Balanced.comparison
#print InvariantTensorRank.Balanced.comparison
#print axioms InvariantTensorRank.Balanced.comparison

#check InvariantTensorRank.Requests.graph_bounds
#print InvariantTensorRank.Requests.graph_bounds
#print axioms InvariantTensorRank.Requests.graph_bounds

#check InvariantTensorRank.Requests.graph_characteristic
#print InvariantTensorRank.Requests.graph_characteristic
#print axioms InvariantTensorRank.Requests.graph_characteristic

#check InvariantTensorRank.Requests.labelled_chunks
#print InvariantTensorRank.Requests.labelled_chunks
#print axioms InvariantTensorRank.Requests.labelled_chunks

#check InvariantTensorRank.Requests.unlabelled_maxima
#print InvariantTensorRank.Requests.unlabelled_maxima
#print axioms InvariantTensorRank.Requests.unlabelled_maxima

#check InvariantTensorRank.Requests.profile_characteristic
#print InvariantTensorRank.Requests.profile_characteristic
#print axioms InvariantTensorRank.Requests.profile_characteristic

#check InvariantTensorRank.Requests.remove_labels
#print InvariantTensorRank.Requests.remove_labels
#print axioms InvariantTensorRank.Requests.remove_labels

#check InvariantTensorRank.relative_via_profile
#print InvariantTensorRank.relative_via_profile
#print axioms InvariantTensorRank.relative_via_profile

#check InvariantTensorRank.Block.unique_coords
#print InvariantTensorRank.Block.unique_coords
#print axioms InvariantTensorRank.Block.unique_coords

#check InvariantTensorRank.Block.lift_permutations
#print InvariantTensorRank.Block.lift_permutations
#print axioms InvariantTensorRank.Block.lift_permutations

#check InvariantTensorRank.Block.fixWord_bounds
#print InvariantTensorRank.Block.fixWord_bounds
#print axioms InvariantTensorRank.Block.fixWord_bounds

#check InvariantTensorRank.Block.coords_bounds
#print InvariantTensorRank.Block.coords_bounds
#print axioms InvariantTensorRank.Block.coords_bounds

#check InvariantTensorRank.invariant_power_sum
#print InvariantTensorRank.invariant_power_sum
#print axioms InvariantTensorRank.invariant_power_sum

#check InvariantTensorRank.uniform_and_powers
#print InvariantTensorRank.uniform_and_powers
#print axioms InvariantTensorRank.uniform_and_powers

#check InvariantTensorRank.content_indicators
#print InvariantTensorRank.content_indicators
#print axioms InvariantTensorRank.content_indicators

#check InvariantTensorRank.exact_rows
#print InvariantTensorRank.exact_rows
#print axioms InvariantTensorRank.exact_rows

#check InvariantTensorRank.fixed_bundle_extensions
#print InvariantTensorRank.fixed_bundle_extensions
#print axioms InvariantTensorRank.fixed_bundle_extensions

#check InvariantTensorRank.bundle_invariant
#print InvariantTensorRank.bundle_invariant
#print axioms InvariantTensorRank.bundle_invariant

#check InvariantTensorRank.bundle_by_permutations
#print InvariantTensorRank.bundle_by_permutations
#print axioms InvariantTensorRank.bundle_by_permutations

#check InvariantTensorRank.Requests.broadcast_slots
#print InvariantTensorRank.Requests.broadcast_slots
#print axioms InvariantTensorRank.Requests.broadcast_slots

#check InvariantTensorRank.Requests.broadcast_reindex
#print InvariantTensorRank.Requests.broadcast_reindex
#print axioms InvariantTensorRank.Requests.broadcast_reindex

#check InvariantTensorRank.Requests.broadcast_same_width
#print InvariantTensorRank.Requests.broadcast_same_width
#print axioms InvariantTensorRank.Requests.broadcast_same_width

#check InvariantTensorRank.Requests.graph_dyadic
#print InvariantTensorRank.Requests.graph_dyadic
#print axioms InvariantTensorRank.Requests.graph_dyadic

#check InvariantTensorRank.Word.taylor_scalar_ne_zero
#print InvariantTensorRank.Word.taylor_scalar_ne_zero
#print axioms InvariantTensorRank.Word.taylor_scalar_ne_zero

#check InvariantTensorRank.Tensor.tendsto_rootRank
#print InvariantTensorRank.Tensor.tendsto_rootRank
#print axioms InvariantTensorRank.Tensor.tendsto_rootRank

#check InvariantTensorRank.Requests.empty_request
#print InvariantTensorRank.Requests.empty_request
#print axioms InvariantTensorRank.Requests.empty_request

#check InvariantTensorRank.Requests.shared_iff_card
#print InvariantTensorRank.Requests.shared_iff_card
#print axioms InvariantTensorRank.Requests.shared_iff_card

#check InvariantTensorRank.Requests.unlabelled_sets
#print InvariantTensorRank.Requests.unlabelled_sets
#print axioms InvariantTensorRank.Requests.unlabelled_sets
