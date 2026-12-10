import Submission.WebSequence3

/-! Simultaneous actual row coding and real redraw on the *same* stationary sample.
No independent choice of a weak limit, an abstract identification of rows, or an extra
rank-vector rounding assumption is used. -/
namespace Erdos101.WebWorld3
open WebSequence3 RankFiniteWiring3 WebCharts3 RankLaw27 StationaryLimit27 PrimaryMarks27 JumpClock27
open MeasureTheory RankRows12
open scoped ENNReal
noncomputable section

variable (s : Data)
abbrev Ω := World Unit D K
abbrev st (j : ℕ) (r : Torus (s.side j)) : Ω := states s.side s.c j r
abbrev law : Measure Ω := μ s.side s.c
abbrev code : Ω → Codes.Code (Fin 4) Rank := Board12.rowCode ax fwd bwd

/-- Honest real scalar valuation of all primary signs in the actual finite chart. -/
def realRaw (j : ℕ) (r : Torus (s.side j)) : PrimaryGeo12.Raw ax (s.W j) (s.side j) r (st s j r) where
  v := rooted (s.c j).raw r
  realizes := by
    constructor
    · intro p; simp [st,states,periodic,enrich,quotient_zero,PrimaryGeo12.sig]
    · intro p; simp [st,states,periodic,enrich,quotient_zero,PrimaryGeo12.sig,encodeSign_neg]
  active := WebCharts3.active _ r
  raw := by
    intro x e h i
    apply Prod.ext
    · exact WebCharts3.raw_eq _ (s.card_le_side j) h i 0
    · exact WebCharts3.raw_eq _ (s.card_le_side j) h i 1

/-- Exact row, next and previous bits on every translated finite test stencil of the torus.
Subtraction for fwd/bwd is computed before wrapping. -/
theorem reads (j : ℕ) (r : Torus (s.side j)) (S : Finset Rank) :
    Board12.Reads (s.W j) (s.side j) r S (code (st s j r)) := by
  apply Board12.reads_states
  · intro x _; exact active _ r x
  · intro i x _ y _ e f he hf
    have H (k : Fin 2) : (st s j r 0).2 (Board12.diff (ax i k) x y)=0 ↔
        PrimaryGeo12.coord ((s.W j).label i e) k=PrimaryGeo12.coord ((s.W j).label i f) k := by
      exact (raw_diff s.side s.c j r x y (ax i k)).trans (by
        rw [show (s.c j).raw (r+quotient _ x) (ax i k) = _ from raw_eq _ (s.card_le_side j) he i k,
          show (s.c j).raw (r+quotient _ y) (ax i k) = _ from raw_eq _ (s.card_le_side j) hf i k])
    exact ⟨H 0,H 1⟩
  · intro i x _ y _ e he hptr
    exact WebCharts3.step _ (s.card_le_side j) he i false ((finite_step_iff s.side s.c j r x (fwd i) (y-x)).mp hptr)
  · intro i x _ y _ e he hptr
    exact WebCharts3.step _ (s.card_le_side j) he i true ((finite_step_iff s.side s.c j r x (bwd i) (y-x)).mp hptr)

/-- Every fixed finite stencil eventually lifts in any translate of the padded torus. -/
lemma padding (k : ℕ) : ∃ N, ∀ j ≥ N, (s.W j).S.card+k ≤ s.side j := by
  refine ⟨k,fun j hj => ?_⟩; have := s.grows j; unfold Data.side; omega

def Safe (ω : Ω) : Prop := ∀ F : Set Ω, IsClosed F →
  (∃ k N : ℕ, ∀ j ≥ N, ∀ r, r ∉ collar (s.side j) k → st s j r ∈ F) → ω ∈ F

/-- The simultaneous real redraw can be used with a field chosen AFTER the state: the
full support property `Safe` is independent of both the field and its valuation. -/
theorem redraw {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {ω : Ω}
    (safe : Safe s ω) (v : Rank × K → F) (hv : PrimaryGeo12.Agrees (PrimaryGeo12.sig ω) v) :
    PrimaryGeo12.Admits {x |tagHot ω x=1} ax v := by
  apply PrimaryGeo12.admits ax s.W s.side (st s) (realRaw s) ω v hv (fun k j r => r ∉ collar (s.side j) k) _ safe
  intro U
  obtain ⟨d,hd⟩ := Board12.window_exists U
  obtain ⟨N,hN⟩ := padding s d
  exact ⟨0,N,fun j hj r _ => Board12.lifted_padded (s.W j) (hN j hj) r hd⟩

/-- Data needed jointly by the ordinal decoder and by primary algebra on one sample. -/
structure Good (ω : Ω) : Prop where
  safe : Safe s ω
  legal : Codes.Legal ShearedWeb12.Web.time (code ω) HereditaryCut.P HereditaryCut.P
  covered : Codes.Covered (code ω)
  bit : ∀ g i, tagHot ω g = 1 → (ptr ω g i).2.2 (go ω g i) = 1

lemma good_ae : ∀ᵐ ω ∂(law s), Good s ω := by
  filter_upwards [safe_laws s.side s.c s.hs, (genuine_steps s.side s.c s.hmiss 4 s.htot).2] with ω safe ge
  refine ⟨safe,?_,?_,?_⟩
  · apply Board12.legal_padded ax fwd bwd s.W s.side (st s) (padding s) (reads s) ω
    intro F hc h
    obtain ⟨N,hN⟩ := h
    exact safe F hc ⟨0,N, fun j hj r _ => hN j hj r⟩
  · exact Board12.covered_of_ptr _ _ _ _ (fun x i h => (ge x i h).1.exists)
  · intro g i h
    have hu := (ge g i h).1
    obtain ⟨a,ha⟩ := hu.exists
    simpa only [go,if_pos h,decode_correct hu ha] using ha

/-- In a sampled good world the integer-valued `RankLaw27.go` used by Palm mass transport
is exactly the displacement of the `RankRows12.Codes.decode` permutation, in both directions. -/
theorem endpoints {ω : Ω} (h : Good s ω) (i : Fin 4) (x : {g // Codes.hot (code ω) g}) :
    ((Codes.decode h.legal h.covered).next i x).val=x.val+go ω x.val (fwd i) ∧
    ((Codes.decode h.legal h.covered).prev i x).val=x.val+go ω x.val (bwd i) := by
  apply Board12.decoded_go
  · exact h.bit x.val _ (by simpa [Codes.hot,code,Board12.rowCode,tagHot] using x.prop)
  · exact h.bit x.val _ (by simpa [Codes.hot,code,Board12.rowCode,tagHot] using x.prop)

end
end Erdos101.WebWorld3
