import Submission.JobBounds
import Submission.RouterAdapters
import Submission.Within

/-! # Feeding a single shared router with three disjoint families of terminals -/
namespace EGJobs
open Finset SimpleGraph EGConnect
open scoped Classical
universe u v w
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I] {β : Type w}

/-- A generic oracle for paths in a reserved subgraph on a block of active terminals.
`U` is the set in which internal vertices have to lie. Caller can choose `G` already
with all its edges touching `U`, preventing clashes between paths and data edges. -/
def Supply (G : SimpleGraph V) (B U : Set V) (len maxUsed maxX : ℕ) : Prop :=
  ∀ (a b : V), a ∈ B → b ∈ B → ∀ (used : SimpleGraph V) (X : Finset V),
    (∀ v, used.degree v ≤ maxUsed) → X.card ≤ maxX → a ∉ X → b ∉ X →
    ∃ p : (G \ used).Walk a b, p.IsPath ∧ p.length ≤ len ∧
      ∀ v ∈ p.support, v ∉ X ∧ (v = a ∨ v = b ∨ v ∈ U)

omit [Fintype V] in
/-- `endsAt` counts a coincident pair only once. -/
lemma ends_le_load (f : Family V I β) (v : V) : (endsAt f.src f.dst v).card ≤ f.load v := by
  classical
  rw [Family.load_eq]
  let s := univ.filter fun i : I ↦ f.src i = v
  let t := univ.filter fun i : I ↦ f.dst i = v
  exact (Finset.card_le_card (show endsAt f.src f.dst v ⊆ s∪t by
    intro i hi; simpa [endsAt, s, t, eq_comm] using hi)).trans (card_union_le ..)

/-- Satisfy an input with numeric budgets for cumulative traffic and simultaneous
requests. A per-job forbidden mask is included in the call to the path oracle. -/
theorem schedule_family {G : SimpleGraph V} {B U : Set V} (f : Family V I β)
    {len R N num D M q : ℕ} (hlim : Limits f num D M q) (hcompat : f.Compatible)
    (hterm : f.Inside B) (hR : 0<R) (hN : num * (len+1) ≤ R*N)
    (oracle : Supply G B U len (2*(R+D)) (N+M*(len+3)+q)) : Nonempty (Schedule G f U) := by
  classical
  let allowed (i : I) : Set V := U \ (f.mask i : Set V)
  obtain ⟨p, h, _⟩ := schedule_paths (G := G) f.batch allowed len R N D M hR
    ((Nat.mul_le_mul_right _ hlim.card_jobs).trans hN)
    (fun v ↦ (ends_le_load f v).trans (hlim.load_le v))
    (show ∀ i, (batchOf f.batch i).card ≤ M by
       intro i; exact (Family.batchCard_eq f _).symm.trans_le (hlim.batch_le _))
    (show ∀ i (used : SimpleGraph V) (X : Finset V),
      (∀ v, used.degree v ≤ 2*(R+D)) → X.card ≤ N+M*(len+3) → f.src i ∉ X → f.dst i ∉ X →
      ∃ p : (G \ used).Walk (f.src i) (f.dst i), p.IsPath ∧ p.length≤len ∧
        (∀ v ∈ p.support, v ∉ X) ∧ ∀ v∈inside p, v∈allowed i by
       intro i used X hdeg hX hs ht
       obtain ⟨ha,hb,hma,hmb⟩ := hterm i
       obtain ⟨p, hp, hl, hps⟩ := oracle _ _ ha hb used (X ∪ f.mask i) hdeg
         ((Finset.card_union_le ..).trans (add_le_add hX (hlim.mask_le i)))
         (by simp [hs,hma]) (by simp [ht,hmb])
       refine ⟨p,hp,hl,fun v hv hin ↦ (hps v hv).1 (Finset.mem_union_left _ hin), ?_⟩
       intro v hv
       rcases mem_inside.mp hv with ⟨hv, hne, hne'⟩
       have ⟨hni, hvc⟩ := hps v hv
       exact ⟨(hvc.resolve_left hne).resolve_left hne', fun hin ↦ hni (Finset.mem_union_right _ hin)⟩)
  refine ⟨⟨p, fun i ↦ h.path i (mem_univ _), fun i j hn ↦ h.edgedis i (mem_univ _) j (mem_univ _) hn,
    ?_, ?_, ?_⟩⟩
  · intro i j hn hco v hv hw
    have hd := h.support_disjoint_of_ends (mem_univ i) (mem_univ j) hn hco
      ((f.compatible_iff.mp hcompat) hn hco)
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)
  · intro i v hv
    by_cases h1 : v = f.src i
    · exact h1 ▸ (hterm i).2.2.1
    by_cases h2 : v = f.dst i
    · exact h2 ▸ (hterm i).2.2.2
    exact (h.allow i (mem_univ _) v (mem_inside.mpr ⟨hv,h1,h2⟩)).2
  · intro i v hv
    by_cases h1 : v = f.src i
    · exact Or.inl h1
    by_cases h2 : v = f.dst i
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (h.allow i (mem_univ _) v (mem_inside.mpr ⟨hv,h1,h2⟩)).1)

/-- Paired-spoke jobs indexed by individual packets; two different requests in
one batch never touch at any endpoint. -/
noncomputable def withinFamily {S : Finset (V×V)} (P : EGWithin.Plan S) :
    Family V P.Site (Fin P.k) := ⟨P.src, P.dst, P.batch, fun _ ↦ ∅⟩

omit [Fintype V] in
lemma within_limits {S : Finset (V×V)} (P : EGWithin.Plan S) {d c : ℕ}
    (hrow : ∀v, EGSpokes.rowDegree S v ≤ d) (hsize : ∀j, (P.group j).card ≤ c) :
    Limits (withinFamily P) S.card (2*d) c 0 := by
  classical
  rw [two_mul]
  exact limits_raw (P.card_site.trans_le P.Q.card_packets_le)
    (fun v ↦ (P.src_load _).trans (hrow v)) (fun v ↦ (P.dst_load _).trans (hrow v))
    (fun z ↦ by convert! (P.batch_load z).trans (hsize z) using 4)

omit [Fintype V] in
lemma within_compatible {S : Finset (V×V)} (P : EGWithin.Plan S) : (withinFamily P).Compatible := by
  rw [Family.compatible_iff]; exact fun _ _ hn hb ↦ P.disjoint_endpoints hb hn

omit [Fintype V] in
lemma within_inside {B : Set V} {S : Finset (V×V)} (P : EGWithin.Plan S)
    (hsub : ∀ e ∈ S, e.1 ∈ B) : (withinFamily P).Inside B := by
  intro i
  exact ⟨hsub _ (P.mem_edge_right i), hsub _ (P.mem_edge_left (P.next i)), by simp [withinFamily], by simp [withinFamily]⟩
end EGJobs
