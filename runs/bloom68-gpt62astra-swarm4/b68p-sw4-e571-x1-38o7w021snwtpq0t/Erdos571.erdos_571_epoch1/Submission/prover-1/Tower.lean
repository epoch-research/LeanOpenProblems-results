import Submission.Transitions
import Submission.StoreGlue

/-!
# Scheduling transitions along dense refinements

A same-shore transition need not initially be available on a specified shore. First
pass to a refinement where one shore remains available below every further refinement.
For switching transitions, both input shores are available by hypothesis, so no such
passage is needed. In both cases, prepend to a stored suffix *before* choosing an
actual input fan in the final refinement.
-/

namespace Erdos571.Spine

open Filter Finset SimpleGraph

open scoped Classical in
/-- In a properly Bool-colored graph, more than `|V| * M` edges suffice for an
ordered `M`-leaf fan on either prescribed leaf shore. Count each edge exactly once,
by its endpoint on the opposite (hub) shore. -/
theorem Fan.exists_onSide_of_many_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : V → Bool) (proper : ∀ v w, G.Adj v w → col v ≠ col w) (b : Bool) (M : ℕ)
    (he : Fintype.card V * M < G.edgeFinset.card) :
    ∃ A : Fan V M, A.fits G ∧ A.onSide col b := by
  classical
  let H := univ.filter fun v => col v ≠ b
  let L := univ.filter fun v => col v = b
  have bip : G.IsBipartiteWith (H : Set V) (L : Set V) := by
    constructor
    · exact Set.disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2 (mem_filter.mp hy).2
    · intro v w hvw
      have hne := proper v w hvw
      simp only [H, L, mem_coe, mem_filter, mem_univ, true_and]
      cases b <;> cases hv : col v <;> cases hw : col w <;> simp_all
  have big : ∑ _ ∈ H, M < ∑ v ∈ H, G.degree v := by
    rw [sum_const, Nat.nsmul_eq_mul, isBipartiteWith_sum_degrees_eq_card_edges bip]
    exact (Nat.mul_le_mul_right M (card_le_univ H)).trans_lt he
  obtain ⟨v, hv, hdeg⟩ := exists_lt_of_sum_lt big
  obtain ⟨e⟩ : Nonempty (Fin M ↪ G.neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,
      card_neighborSet_eq_degree] using hdeg.le)
  let A : Fan V M := ⟨v, e.trans (Function.Embedding.subtype _),
    fun l => ((e l).property : G.Adj v _).ne⟩
  refine ⟨A, fun l => (e l).property, fun l => ?_⟩
  exact (mem_filter.mp (bip.mem_of_mem_adj hv ((e l).property : G.Adj v _))).2

variable {S : HostSeq} {k r c t : ℕ}

/-- The density and growth hypotheses give the required input buffer on both
shores at all sufficiently large indices, with no degree-regularity hypothesis. -/
theorem eventually_fan_onSide (hS : S.Dense) (hD : Tendsto S.D atTop atTop)
    (hn : Tendsto S.n atTop atTop) (M : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ b : Bool, ∃ A : Fan (Fin (S.n i)) M,
      A.fits (S.G i) ∧ A.onSide (S.color i) b := by
  classical
  obtain ⟨C, hC⟩ := hS
  filter_upwards [hC, hD.eventually_gt_atTop (C * M), hn.eventually_gt_atTop 0] with i hi hDi hni
  intro b
  apply Fan.exists_onSide_of_many_edges (S.G i) (S.color i) (S.proper i) b M
  rw [Fintype.card_fin]
  by_contra! h
  have hle := hi.trans (Nat.mul_le_mul_left C h)
  rw [show C * (S.n i * M) = S.n i * (C * M) by ac_rfl] at hle
  exact (Nat.mul_lt_mul_of_pos_left hDi hni).not_ge hle

/-- Choose the fan in the *refined* edge set. Both scale limits pass through the
strictly increasing index map, and `F` carries density of its own output. -/
theorem eventually_fan_onSide_ref (F : S.Ref) (hD : Tendsto S.D atTop atTop)
    (hn : Tendsto S.n atTop atTop) (M : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ b : Bool, ∃ A : Fan (Fin (S.n (F.val.index i))) M,
      A.fits (F.val.G i) ∧ A.onSide (S.color (F.val.index i)) b :=
  eventually_fan_onSide F.dense (F.val.tendsto_D hD) (F.val.tendsto_n hn) M

/-- A transition can deliver into an earlier, larger graph. The input fan still
fits `T.G i`; the output fan and every offered path are lifted on the same vertices. -/
theorem Delivers.lift_output (F : S.Step) (T : F.out.Step) {b b' : Bool}
    (hd : Delivers T b b' k r c t) : Delivers (F.comp T) b b' k r c t := by
  intro m' hm'
  obtain ⟨M, hM, h⟩ := hd m' hm'
  refine ⟨M, hM, fun Z => ?_⟩
  filter_upwards [h Z] with i hi
  intro A W hA hb hAW hW
  obtain ⟨B, hB, hb', hBW, ho⟩ := hi A W hA hb hAW hW
  exact ⟨B, B.fits_mono (F.le (T.index i)) hB, hb', hBW, ho.mono (F.le (T.index i))⟩

/-- A same-shore transition of shade `b` is available after some dense refinement. -/
def Available (S : HostSeq) (b : Bool) (k r c t : ℕ) : Prop :=
  ∃ T : S.Ref, Delivers T.val b b k r c t

/-- Availability can only be lost on passing to a refinement. -/
theorem Available.of_ref (F : S.Ref) {b : Bool} (ha : Available F.out b k r c t) :
    Available S b k r c t := by
  obtain ⟨T, hd⟩ := ha
  exact ⟨F.comp T, Delivers.lift_output F.val T.val hd⟩

/-- Find one shore available below *every* further dense refinement. If `false` is
not available everywhere, pass to a refinement missing it. Lifting a transition
shows that it is still missing at all descendants, so `true` must persist there. -/
theorem exists_persistent_shade (hS : S.Dense)
    (hlocal : ∀ F : S.Ref, ∃ T : F.out.Ref, ∃ b : Bool, Delivers T.val b b k r c t) :
    ∃ (F : S.Ref) (b : Bool), ∀ T : F.out.Ref, Available T.out b k r c t := by
  classical
  by_cases every : ∀ F : S.Ref, Available F.out false k r c t
  · exact ⟨HostSeq.Ref.id S hS, false, fun T => every T⟩
  · obtain ⟨F, hF⟩ := not_forall.mp every
    refine ⟨F, true, fun T => ?_⟩
    obtain ⟨A, b, ha⟩ := hlocal (F.comp T)
    cases b with
    | false => exact (hF (Available.of_ref T ⟨A, ha⟩)).elim
    | true => exact ⟨A, ha⟩

/-- Iterate an arbitrary rule on states with specified input and output shades.
The suffix starts at `shade (next q)`; prepending a transition makes its new
initial shade `shade q`. All paths of the store live in the original host `S`. -/
theorem stores_iterate {Q : Type*} (F : S.Ref) (shade : Q → Bool) (next : Q → Q)
    (hd : ∀ (T : F.out.Ref) (q : Q), ∃ A : T.out.Ref,
      Delivers A.val (shade q) (shade (next q)) k r c t)
    (Nrow : ℕ) (q : Q) :
    ∃ T : F.out.Ref, Stores (F.comp T).val (shade q) k (Nrow*r) c t := by
  induction Nrow generalizing q with
  | zero =>
    refine ⟨HostSeq.Ref.id F.out F.dense, ?_⟩
    rw [Nat.zero_mul]
    exact Stores.zero F.val (shade q) k c t
  | succ N ih =>
    obtain ⟨T, hT⟩ := ih (next q)
    obtain ⟨A, hA⟩ := hd T q
    refine ⟨T.comp A, ?_⟩
    rw [Nat.succ_mul, Nat.add_comm]
    exact Stores.prepend (F.comp T).val A.val hT hA

/-- A single fixed shade works for towers of every finite height. The dense
refinement on which the completed suffix is stored may depend on the height. -/
theorem exists_stores_same (hS : S.Dense)
    (hlocal : ∀ F : S.Ref, ∃ T : F.out.Ref, ∃ b : Bool, Delivers T.val b b k r c t) :
    ∃ b : Bool, ∀ Nrow : ℕ, ∃ F : S.Ref, Stores F.val b k (Nrow*r) c t := by
  obtain ⟨F, b, hb⟩ := exists_persistent_shade hS hlocal
  refine ⟨b, fun Nrow => ?_⟩
  obtain ⟨T, hs⟩ := stores_iterate F (fun _ : Unit => b) id (fun T _ => hb T) Nrow ()
  exact ⟨F.comp T, hs⟩

/-- Switching transitions can start on either requested shore. The recursion
asks for the opposite shore for the suffix, rather than stabilizing one shade. -/
theorem exists_stores_switching (hS : S.Dense)
    (hlocal : ∀ (F : S.Ref) (b : Bool), ∃ T : F.out.Ref, Delivers T.val b (!b) k r c t)
    (Nrow : ℕ) (b : Bool) : ∃ F : S.Ref, Stores F.val b k (Nrow*r) c t := by
  let F := HostSeq.Ref.id S hS
  obtain ⟨T, hs⟩ := stores_iterate F (id : Bool → Bool) Bool.not
    (fun T q => hlocal (F.comp T) q) Nrow b
  exact ⟨F.comp T, hs⟩

/-- Realize a stored strip using the refined graph for its input fan and the
empty taboo. On the original sequence this gives arbitrarily large indices,
and the thinned initial state still has the prescribed leaf shore. -/
theorem Stores.frequently_strip (F : S.Ref) {b : Bool} (hs : Stores F.val b k r c t)
    (hD : Tendsto S.D atTop atTop) (hn : Tendsto S.n atTop atTop) :
    ∃ᶠ i : ℕ in atTop, ∃ P : Strip (S.G i) k r c t, (P.state 0).onSide (S.color i) b := by
  obtain ⟨M, _, h⟩ := hs
  apply F.val.strict.tendsto_atTop.frequently
  apply Eventually.frequently
  filter_upwards [h 0, eventually_fan_onSide_ref F hD hn M] with i hi hfan
  obtain ⟨A, hA, hb⟩ := hfan b
  obtain ⟨g, P, h0, _⟩ := hi A ∅ hA hb (by simp) (by simp)
  refine ⟨P, ?_⟩
  rw [h0]
  exact fun l => hb (g l)

/-- Forget the input shore and the ability to take arbitrarily large indices. -/
theorem Stores.exists_strip (F : S.Ref) {b : Bool} (hs : Stores F.val b k r c t)
    (hD : Tendsto S.D atTop atTop) (hn : Tendsto S.n atTop atTop) :
    ∃ i, Nonempty (Strip (S.G i) k r c t) :=
  (Stores.frequently_strip F hs hD hn).exists.imp fun _ ⟨P, _⟩ => ⟨P⟩

/-- Assemble any number of same-shore transitions into an actual strip. The
local transition's shade may initially depend on the refinement. -/
theorem exists_strip_same (hS : S.Dense) (hD : Tendsto S.D atTop atTop)
    (hn : Tendsto S.n atTop atTop)
    (hlocal : ∀ F : S.Ref, ∃ T : F.out.Ref, ∃ b : Bool, Delivers T.val b b k r c t)
    (Nrow : ℕ) : ∃ i, Nonempty (Strip (S.G i) k (Nrow*r) c t) := by
  obtain ⟨_, hall⟩ := exists_stores_same hS hlocal
  obtain ⟨F, hs⟩ := hall Nrow
  exact Stores.exists_strip F hs hD hn

/-- Assemble switching transitions when each requested orientation is locally
available. For a prescribed initial shore use `exists_stores_switching` followed
by `Stores.frequently_strip`. -/
theorem exists_strip_switching (hS : S.Dense) (hD : Tendsto S.D atTop atTop)
    (hn : Tendsto S.n atTop atTop)
    (hlocal : ∀ (F : S.Ref) (b : Bool), ∃ T : F.out.Ref, Delivers T.val b (!b) k r c t)
    (Nrow : ℕ) : ∃ i, Nonempty (Strip (S.G i) k (Nrow*r) c t) := by
  obtain ⟨F, hs⟩ := exists_stores_switching hS hlocal Nrow false
  exact Stores.exists_strip F hs hD hn

end Erdos571.Spine
