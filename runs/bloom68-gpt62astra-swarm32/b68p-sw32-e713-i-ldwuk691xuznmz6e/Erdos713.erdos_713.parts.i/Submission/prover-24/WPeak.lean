import Submission.PortGraph29
import Submission.WPattern

/-! ## Sparse-order lower bounds for the compiled two-swap patterns -/

open SimpleGraph Finset Fintype Filter
open scoped Classical

namespace Erdos713.WPeak

abbrev H (m M : ℕ) (hm : 3 ≤ m) := PortGraph.graph (@WPattern.Inc M) (WPattern.slot hm)
abbrev F (m : ℕ) (hm : 3 ≤ m) := H m m hm

/-- The bounds only use the fact that the frame supports enough transversal lines. -/
theorem free {m M : ℕ} (hm : 3 ≤ m) (hM : 4*m-1 < 6*M) (K : Type*) [Field K] [CharP K 2] :
    (H m M hm).Free ((WPattern.polarity K).comap (Prod.fst : WPattern.Pt K × Fin (4*m-1) → _)) := by
  apply PortGraph.free_blowup _ _ _ (4*m-1) (Fintype.card_fin _) (by omega) (by omega)
  · exact fun hxy ha hb hc hd ↦ WPattern.polarity_codeg hxy ha hb hc hd
  · intro f g h₁ h₂
    apply WPattern.projection_false (by omega) hM f g f.injective _ h₂
    intro v
    convert! h₁ v using 2; ext; simp only [mem_filter,mem_univ,true_and]

private lemma degree_blow {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (t : ℕ) (v : V) (i : Fin t) : (G.comap (Prod.fst : V × Fin t → _)).degree (v,i) = G.degree v*t := by
  have h : (G.comap (Prod.fst : V × Fin t → _)).neighborFinset (v,i) = (G.neighborFinset v) ×ˢ univ := by
    ext u; simp [SimpleGraph.comap_adj]
  simp only [degree,h,card_product,card_univ,Fintype.card_fin]

theorem dyadic_lower {m M k : ℕ} (hm : 3 ≤ m) (hM : 4*m-1 < 6*M) (hk : k ≠ 0) :
    (4*m-1)^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber ((4*m-1)*4^k) (H m M hm) := by
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2^k := (Fintype.card_eq_nat_card).trans (GaloisField.card 2 k hk)
  let t := 4*m-1
  let W := WPattern.Pt K × Fin t
  let G := (WPattern.polarity K).comap (Prod.fst : W → _)
  have hp : (2^k)^2 = (4:ℕ)^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcard : Fintype.card W = t*4^k := by
    change Fintype.card ((K × K) × Fin t) = t*4^k
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,hq,← sq,hp,mul_comm]
  have hdeg : ∀ w : W, (2^k-1)*t ≤ G.degree w := by
    rintro ⟨v,i⟩
    change (2^k-1)*t ≤ ((WPattern.polarity K).comap (Prod.fst : WPattern.Pt K × Fin t → _)).degree (v,i)
    rw [degree_blow,← hq]
    exact Nat.mul_le_mul_right t (WPattern.polarity_min_degree v)
  have hsum := Finset.sum_le_sum (s := (univ : Finset W)) (fun v _ ↦ hdeg v)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,hcard] at hsum
  have hsum' : t*4^k*((2^k-1)*t) ≤ 2 * G.edgeFinset.card := by
    apply hsum.trans_eq
    convert! G.sum_degrees_eq_twice_card_edges
  have hfree : (H m M hm).Free G := free hm hM K
  have hle := card_edgeFinset_le_extremalNumber hfree
  rw [hcard] at hle
  change t^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber (t*4^k) _
  calc _ = t*4^k*((2^k-1)*t) := by rw [← hp]; ring
       _ ≤ 2 * G.edgeFinset.card := hsum'
       _ ≤ _ := Nat.mul_le_mul_left 2 hle

theorem F_peak {m : ℕ} (hm : 3 ≤ m) : ∀ᶠ k : ℕ in atTop,
    (4*m-1)^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber ((4*m-1)*4^k) (F m hm) :=
  (eventually_gt_atTop (0:ℕ)).mono fun _ hk ↦ dyadic_lower hm (by omega) hk.ne'

/-- Use the conjecture as stated on `Fin q` for any graph on a finite type. -/
theorem finite_transfer
    (hc : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c*(n : ℝ)^α))
    {W : Type*} [Fintype W] (G : SimpleGraph W) (hb : G.IsBipartite) (he : 2 ≤ G.edgeFinset.card) :
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c*(n : ℝ)^α) := by
  classical
  let e := Fintype.equivFin W
  let H := G.map e
  let f : G ≃g H := SimpleGraph.Iso.map e G
  have hH : H.IsBipartite := SimpleGraph.Colorable.of_hom f.symm.toHom hb
  have hE : H.edgeFinset.card = G.edgeFinset.card := by
    convert! card_edgeFinset_map e.toEmbedding G using 1
  obtain ⟨α,c,hα,hc0,hs⟩ := hc _ H hH (by
    convert! he.trans_eq hE.symm using 1
    simp only [edgeFinset_card, Fintype.card_eq_nat_card])
  refine ⟨α,c,hα,hc0,?_⟩
  simpa only [extremalNumber_congr_right f] using hs

end Erdos713.WPeak
