import Submission.ProxyPool
import Submission.QuotaSample
import Submission.DenseNumbers

/-! # Selecting eligible vertices and compatible proxy edges simultaneously -/

open scoped Classical
open Finset SimpleGraph

namespace Erdos184Prep

variable {V K I : Type*} [Fintype V] [Fintype K]

noncomputable def proxySlice (G : SimpleGraph V) (f : V → K) (T : Finset V) (c : Sym2 K) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => e.map f = c ∧ ∀ v ∈ e, v ∈ T)

@[simp] theorem mem_proxySlice {G : SimpleGraph V} {f : V → K} {T : Finset V} {c : Sym2 K}
    {e : Sym2 V} : e ∈ proxySlice G f T c ↔
      e ∈ G.edgeSet ∧ e.map f = c ∧ ∀ v ∈ e, v ∈ T := by
  simp [proxySlice]

private theorem lost_card_le (p : Finset (Sym2 V)) (X : Finset V) :
    p.card ≤ (p.filter (fun e => ∀ v ∈ e, v ∉ X)).card +
      ∑ v ∈ X, (p.filter (fun e => v ∈ e)).card := by
  classical
  let q := p.filter (fun e => ∀ v ∈ e, v ∉ X)
  let t := X.biUnion (fun v => p.filter (fun e => v ∈ e))
  have ht : p \ q ⊆ t := by
    intro e he
    obtain ⟨hep,h⟩ := mem_sdiff.mp he
    have h' : ¬∀ v ∈ e, v ∉ X := fun h' => h (mem_filter.mpr ⟨hep, h'⟩)
    push_neg at h'
    obtain ⟨v,hve,hv⟩ := h'
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hep,hve⟩⟩
  calc
    p.card ≤ (p \ q).card + q.card := Finset.card_le_card_sdiff_add_card
    _ ≤ t.card + q.card := Nat.add_le_add_right (card_le_card ht) _
    _ ≤ q.card + _ := by have := Finset.card_biUnion_le (s := X) (t := fun v => p.filter (fun e => v ∈ e)); dsimp [t] at *; omega

/-- Unordered-pair capacity holds even on the unused diagonal cluster classes.
The error in the size of `X` is the sum of the hub loss and the floating coordinates. -/
theorem choose_proxy_quotas
    (G : SimpleGraph V) (f : V → K) (E : Finset V) (L k : ℕ) (hL : 0 < L) :
    ∃ (X : Finset V) (J : Sym2 K → Finset (Sym2 V)),
      X ⊆ E ∧
      E.card ≤ 8*(X.card + Fintype.card (Sym2 K) + 1) +
        4*Fintype.card (Sym2 K)*k/L ∧
      (∀ c, J c ⊆ proxySlice G f (E \ X) c) ∧
      (∀ c (v : V), ((J c).filter (fun e => v ∈ e)).card ≤ L) ∧
      (∀ c, min k ((proxySlice G f X c).card) ≤ (J c).card) := by
  classical
  obtain ⟨P,Z,hPE,hPM,hPL,hZ,hsat⟩ := capped_proxy_pools (proxySlice G f E) L (2*k)
  let w (c : Sym2 K) (v : V) := ((P c).filter (fun e => v ∈ e)).card
  obtain ⟨X,hXZ,hsize,hload⟩ := Erdos184Aux.quota_sample (E \ Z) w 8 (by decide)
  let J (c : Sym2 K) := (P c).filter (fun e => ∀v∈e, v ∉ X)
  have hXE : X ⊆ E := hXZ.trans sdiff_subset
  have hjP (c : Sym2 K) : J c ⊆ P c := filter_subset _ _
  refine ⟨X,J,hXE,?_,?_,?_,?_⟩
  · have hz : Z.card ≤ 4*Fintype.card (Sym2 K)*k/L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      exact hZ.trans_eq (by ring)
    have hcard := Finset.card_le_card_sdiff_add_card (s := E) (t := Z)
    omega
  · intro c e he
    obtain ⟨hed,hef,heE⟩ := mem_proxySlice.mp (hPE c (hjP c he))
    exact mem_proxySlice.mpr ⟨hed,hef,fun v hv => mem_sdiff.mpr ⟨heE v hv,(mem_filter.mp he).2 v hv⟩⟩
  · intro c v
    exact (card_le_card (filter_subset_filter _ (hjP c))).trans (hPL c v)
  · intro c
    have hsum := calc
      8 * (∑ v ∈ X, w c v) ≤ ∑ v ∈ E \ Z, w c v := hload c
      _ ≤ ∑ v, w c v := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * (P c).card := sum_incidence_card_le_two _
    have hl : (P c).card ≤ (J c).card + ∑ v ∈ X, w c v := lost_card_le _ X
    by_cases h : (P c).card = 2*k
    · exact (min_le_left _ _).trans (by omega)
    · have hm : (P c).card < 2*k := lt_of_le_of_ne (hPM c) h
      have hsub : proxySlice G f X c ⊆ P c \ J c := by
        intro e he
        obtain ⟨hed,hef,heX⟩ := mem_proxySlice.mp he
        refine mem_sdiff.mpr ⟨?_,?_⟩
        · have heE : e ∈ proxySlice G f E c := mem_proxySlice.mpr ⟨hed,hef,fun v hv => hXE (heX v hv)⟩
          by_contra heP
          obtain ⟨v,hv,hvZ⟩ := hsat c hm e heE heP
          exact (mem_sdiff.mp (hXZ (heX v hv))).2 hvZ
        · intro heJ
          obtain ⟨v,hve⟩ : ∃ v : V, v ∈ e := by
            induction e using Sym2.inductionOn with | _ a b => exact ⟨a, by simp⟩
          exact (mem_filter.mp heJ).2 _ hve (heX _ hve)
      have hsub' := card_le_card hsub
      have hsq := card_sdiff_add_card_eq_card (hjP c)
      exact (min_le_right _ _).trans (by omega)

end Erdos184Prep

namespace Erdos184Aux

open Erdos184Prep

/-- Finite cluster-stage interface for the semidense path-completion argument. -/
lemma DenseSetup.chooseProxy {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset V} {q : ℕ} (D : DenseSetup G A q) (hs : DenseScale (Fintype.card V) q) :
    ∃ (X : Finset V) (J : Sym2 (Fin (q^5)) → Finset (Sym2 V)),
      X ⊆ D.ports ∧ Fintype.card V ≤ 128*X.card ∧
      (∀ c e, e ∈ J c → e ∈ G.edgeSet ∧ e.map D.block = c ∧ ∀ z ∈ e, z ∈ D.ports ∧ z ∉ X) ∧
      (∀ c v, ((J c).filter (fun e => v ∈ e)).card ≤ q^42) ∧
      (∀ c, min (2*Fintype.card V)
          (((G.edgeFinset.filter (fun e => ∀v∈e, v∈X)).filter (fun e => e.map D.block = c)).card) ≤
        (J c).card) := by
  classical
  have hq : 0 < q := lt_of_lt_of_le (by decide) hs.large
  obtain ⟨X,J,hXD,hcard,hJE,hload,hcap⟩ :=
    choose_proxy_quotas G D.block D.ports (q^42) (2*Fintype.card V) (by positivity)
  refine ⟨X,J,hXD, hs.quota_size D.many (card_sym2_labels q) (by omega), ?_, hload, ?_⟩
  · intro c e he
    obtain ⟨heG,hc,heD⟩ := mem_proxySlice.mp (hJE c he)
    exact ⟨heG,hc,fun z hz => mem_sdiff.mp (heD z hz)⟩
  · intro c
    convert! hcap c using 3
    ext e
    simp [and_assoc, and_left_comm, and_comm]

end Erdos184Aux
