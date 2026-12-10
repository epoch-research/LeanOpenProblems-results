import FormalConjecturesUtil

/-! # The critical bucket at odd link length (§5)

`P` labels actual path candidates, not just pairs of tips and starts. A footprint is the
entire set of vertices of a path *except* the common root `u`. No ambient type need be finite.
-/

open Finset
namespace Erdos571.OddBucket

/-- Finite incidence data from the chosen internally disjoint paths to each tip. -/
structure System (V B P : Type*) where
  u : V
  Y : Finset V
  N : Finset V
  paths : Finset P
  bucket : V → B
  tip : P → V
  start : P → V
  foot : P → Finset V
  tip_Y : ∀ {p}, p ∈ paths → tip p ∈ Y
  start_N : ∀ {p}, p ∈ paths → start p ∈ N
  tip_foot : ∀ {p}, p ∈ paths → tip p ∈ foot p
  start_foot : ∀ {p}, p ∈ paths → start p ∈ foot p
  u_not_foot : ∀ {p}, p ∈ paths → u ∉ foot p
  unique_off_tip : ∀ {p q}, p ∈ paths → q ∈ paths → tip p = tip q →
    ∀ {v}, tip p ≠ v → v ∈ foot p → v ∈ foot q → p = q

variable {V B P : Type*}
namespace System
variable (I : System V B P)
open Classical in
noncomputable def buckets := I.Y.image I.bucket
open Classical in
noncomputable def tips (b : B) := I.Y.filter (fun y ↦ I.bucket y = b)
open Classical in
noncomputable def ending (y : V) := I.paths.filter (fun p ↦ I.tip p = y)
open Classical in
/-- The full fan across *all* tips, unaffected by bucket selection, taboos, or packing. -/
noncomputable def fan (x : V) := I.paths.filter (fun p ↦ I.start p = x)
noncomputable def high (T : ℕ) := I.paths.filter (fun p ↦ T ≤ #(I.fan (I.start p)))
open Classical in
noncomputable def rich (T : ℕ) (b : B) := (I.high T).filter (fun p ↦ I.bucket (I.tip p) = b)
end System

/-- Output of the bucket selection. `tips_injOn` and `starts_injOn` give distinctness. -/
structure Selection (I : System V B P) (b : B) (W : Finset V) (T m : ℕ) (S : Finset P) : Prop where
  card_eq : #S = m
  subset : S ⊆ I.paths
  bucket_eq : ∀ p ∈ S, I.bucket (I.tip p) = b
  high : ∀ p ∈ S, T ≤ #(I.fan (I.start p))
  avoids : ∀ p ∈ S, Disjoint (I.foot p) W
  disjoint : (S : Set P).PairwiseDisjoint I.foot

namespace Selection
variable {I : System V B P} {b W T m S} (h : Selection I b W T m S)
include h
theorem tips_injOn : Set.InjOn I.tip S := pairwiseDisjoint_singleton_iff_injOn.mp
  (h.disjoint.mono_on (fun _ hp ↦ singleton_subset_iff.mpr (I.tip_foot (h.subset hp))))
theorem starts_injOn : Set.InjOn I.start S := pairwiseDisjoint_singleton_iff_injOn.mp
  (h.disjoint.mono_on (fun _ hp ↦ singleton_subset_iff.mpr (I.start_foot (h.subset hp))))
end Selection

open Classical in
/-- A single union bound, also used with the off-start spine collision estimate. -/
private theorem exists_avoids (Q : Finset P) (f : P → Finset V) (W : Finset V) {L : ℕ}
    (hit : ∀ v ∈ W, #(Q.filter (fun p ↦ v ∈ f p)) ≤ L) (big : #W * L < #Q) :
    ∃ p ∈ Q, Disjoint (f p) W := by
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card ((card_biUnion_le_card_mul W _ L hit).trans_lt big)
  exact ⟨p, hp, disjoint_left.mpr fun _ hv hw ↦ hn (mem_biUnion.mpr ⟨_, hw, mem_filter.mpr ⟨hp, hv⟩⟩)⟩

open Classical in
/-- Choose a tail from an entire high fan. The caller only bounds collisions *away* from `x`;
`W` may contain `x`. Iterate with an enlarged taboo for successive tails. -/
theorem fresh_tail (I : System V B P) (x : V) (W : Finset V) {L T : ℕ}
    (high : T ≤ #(I.fan x)) (hit : ∀ v ∈ W, v ≠ x → #((I.fan x).filter (fun p ↦ v ∈ I.foot p)) ≤ L)
    (budget : #(W.erase x) * L < T) : ∃ p ∈ I.fan x, Disjoint (I.foot p) (W.erase x) :=
  exists_avoids _ _ _ (fun v hv ↦ hit v (mem_of_mem_erase hv) (ne_of_mem_erase hv)) (budget.trans_le high)

open Classical in
private theorem pack (Q : Finset P) (f : P → Finset V) (W : Finset V) {j L m : ℕ}
    (ne : ∀ p ∈ Q, (f p).Nonempty) (size : ∀ p ∈ Q, #(f p) ≤ j)
    (hit : ∀ v, #(Q.filter (fun p ↦ v ∈ f p)) ≤ L) (big : (#W + m*j)*L < #Q) :
    ∃ S ⊆ Q, #S = m ∧ (∀ p ∈ S, Disjoint (f p) W) ∧ (S : Set P).PairwiseDisjoint f := by
  suffices ∀ k ≤ m, ∃ S ⊆ Q, #S = k ∧ (∀ p ∈ S, Disjoint (f p) W) ∧ (S : Set P).PairwiseDisjoint f
    from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨∅, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hs, hc, hW, hd⟩ := ih (by omega)
    have hU : #(W ∪ S.biUnion f) ≤ #W + m*j := (card_union_le ..).trans (Nat.add_le_add_left
      ((card_biUnion_le_card_mul S f j (fun p hp ↦ size p (hs hp))).trans (Nat.mul_le_mul_right _ (by omega))) _)
    obtain ⟨p, hp, hf⟩ := exists_avoids Q f _ (fun v _ ↦ hit v) ((Nat.mul_le_mul_right L hU).trans_lt big)
    obtain ⟨hpW, hpS⟩ := disjoint_union_right.mp hf
    have sep := (disjoint_biUnion_right _ _ _).mp hpS
    have hn : p ∉ S := fun h ↦ (ne p hp).ne_empty (disjoint_self.mp (sep p h))
    refine ⟨insert p S, insert_subset hp hs, by simp [hn, hc], (forall_mem_insert ..).mpr ⟨hpW, hW⟩, ?_⟩
    rw [coe_insert]; exact hd.insert (fun q hq _ ↦ sep q hq)

/-- Charging low paths globally, then averaging the high paths by bucket. -/
theorem rich_bucket (I : System V B P) {C T q : ℕ} (hc : ∀ y ∈ I.Y, #(I.ending y) = C)
    (budget : #I.N * T + #I.buckets * q < #I.Y * C) : ∃ b ∈ I.buckets, q < #(I.rich T b) := by
  classical
  let low := fun p ↦ ¬ T ≤ #(I.fan (I.start p))
  let X := I.N.filter (fun x ↦ ¬ T ≤ #(I.fan x))
  have sub : I.paths.filter low ⊆ X.biUnion I.fan := by
    intro p hp
    obtain ⟨hp, hl⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨I.start p, mem_filter.mpr ⟨I.start_N hp, hl⟩, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hl : #(I.paths.filter low) ≤ #I.N * T := (card_le_card sub).trans
    ((card_biUnion_le_card_mul X I.fan T (fun _ hx ↦ (not_le.mp (mem_filter.mp hx).2).le)).trans
      (Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))))
  have htot : #I.Y * C ≤ #I.paths := by
    rw [mul_comm]; exact mul_card_image_le_card_of_maps_to (fun _ hp ↦ I.tip_Y hp) C (fun y hy ↦ (hc y hy).ge)
  have split : #(I.high T) + #(I.paths.filter low) = #I.paths := card_filter_add_card_filter_not _
  exact exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun p hp ↦ mem_image_of_mem I.bucket
    (I.tip_Y (mem_filter.mp hp).1)) (show #I.buckets * q < #(I.high T) by omega)

open Classical in
/-- A forbidden vertex hits at most one path per *other* tip in this bucket, and at most
`C` at itself. This bound also applies to subcollections (e.g. high paths only). -/
theorem bucket_hit (I : System V B P) {C : ℕ} (hc : ∀ y ∈ I.Y, #(I.ending y) = C)
    {b : B} {Q : Finset P} (hQ : Q ⊆ I.paths) (hb : ∀ p ∈ Q, I.bucket (I.tip p) = b) (v : V) :
    #(Q.filter (fun p ↦ v ∈ I.foot p)) ≤ #(I.tips b) + C := by
  let H := Q.filter (fun p ↦ v ∈ I.foot p)
  have hout : #(H.filter (fun p ↦ I.tip p ≠ v)) ≤ #(I.tips b) := by
    apply card_le_card_of_injOn I.tip
    · intro p hp
      have hpQ := (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_filter.mpr ⟨I.tip_Y (hQ hpQ), hb p hpQ⟩
    · intro p hp q hq eq
      simp only [H, mem_coe, mem_filter] at hp hq
      exact I.unique_off_tip (hQ hp.1.1) (hQ hq.1.1) eq hp.2 hp.1.2 hq.1.2
  have hin : #(H.filter (fun p ↦ I.tip p = v)) ≤ #(I.ending v) :=
    card_le_card (filter_subset_filter _ ((filter_subset _ Q).trans hQ))
  have he : #(I.ending v) ≤ C := by
    by_cases hv : v ∈ I.Y
    · exact (hc v hv).le
    · have : I.ending v = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hp ↦
        hv ((mem_filter.mp hp).2 ▸ I.tip_Y (mem_filter.mp hp).1))
      simp [this]
  have split : #(H.filter (fun p ↦ I.tip p = v)) + #(H.filter (fun p ↦ I.tip p ≠ v)) = #H :=
    card_filter_add_card_filter_not _
  change #H ≤ _; omega

/-- Unscaled product inequality. `W` can depend on the bucket, e.g. include its hub. -/
theorem critical_bucket_raw (I : System V B P) (W : B → Finset V) {C T s w m j : ℕ}
    (hc : ∀ y ∈ I.Y, #(I.ending y) = C) (hs : ∀ b ∈ I.buckets, #(I.tips b) ≤ s)
    (hw : ∀ b ∈ I.buckets, #(W b) ≤ w) (hj : ∀ p ∈ I.paths, #(I.foot p) ≤ j)
    (budget : #I.N * T + #I.buckets * ((w + m*j)*(s+C)) < #I.Y * C) :
    ∃ b ∈ I.buckets, ∃ S, Selection I b (W b) T m S := by
  classical
  obtain ⟨b, hb, big⟩ := rich_bucket I hc budget
  have sub : I.rich T b ⊆ I.paths := (filter_subset ..).trans (filter_subset ..)
  have buck : ∀ p ∈ I.rich T b, I.bucket (I.tip p) = b := fun _ hp ↦ (mem_filter.mp hp).2
  obtain ⟨S, hS, hn, hW, hd⟩ := pack (I.rich T b) I.foot (W b)
    (fun _ hp ↦ ⟨_, I.tip_foot (sub hp)⟩) (fun p hp ↦ hj p (sub hp))
    (fun v ↦ (bucket_hit I hc sub buck v).trans (Nat.add_le_add_right (hs b hb) C))
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (hw b hb) _)).trans_lt big)
  exact ⟨b, hb, S, hn, hS.trans sub, fun p hp ↦ buck p (hS hp),
    fun _ hp ↦ (mem_filter.mp (mem_filter.mp (hS hp)).1).2, hW, hd⟩

/-- Scale form, with `h = j-2` in §5. Fix the bounds and any desired amplitude `A`, then
choose `C ≥ eta*K*(A+(w+m*j)*(K+1)) + 1`. Every `d ≥ C` works, uniformly in `h`.
`eta` is a reciprocal-density denominator; the endpoint hypothesis uses no rounded division. -/
theorem critical_bucket (I : System V B P) (W : B → Finset V) {eta K A C d h w m j : ℕ}
    (hC : eta*K*(A + (w+m*j)*(K+1)) < C) (hd : C ≤ d)
    (hY : d^(h+1) ≤ eta * #I.Y) (hN : #I.N ≤ K*d) (hB : #I.buckets ≤ K*d^h)
    (hc : ∀ y ∈ I.Y, #(I.ending y) = C) (hs : ∀ b ∈ I.buckets, #(I.tips b) ≤ K*d)
    (hw : ∀ b ∈ I.buckets, #(W b) ≤ w) (hj : ∀ p ∈ I.paths, #(I.foot p) ≤ j) :
    ∃ b ∈ I.buckets, ∃ S, Selection I b (W b) (A*d^h) m S := by
  apply critical_bucket_raw I W hc hs hw hj
  have hYpos := Nat.pos_of_mul_pos_left ((pow_pos (show 0 < d by omega) _).trans_le hY)
  calc
    _ ≤ K*d*(A*d^h) + K*d^h*((w+m*j)*(K*d+d)) := by gcongr
    _ = (K*(A + (w+m*j)*(K+1))) * d^(h+1) := by rw [pow_succ]; ring
    _ ≤ (K*(A + (w+m*j)*(K+1))) * (eta * #I.Y) := Nat.mul_le_mul_left _ hY
    _ = (eta*K*(A + (w+m*j)*(K+1))) * #I.Y := by ring
    _ < C * #I.Y := Nat.mul_lt_mul_of_pos_right hC hYpos
    _ = _ := Nat.mul_comm ..

/-- If the endpoint lower bound uses floor division in `ℕ`, use `2*eta` in
`critical_bucket`. The extra condition `eta ≤ n` is automatic eventually for `n = d^(h+1)`. -/
theorem density_of_floor {eta n y : ℕ} (he : 0 < eta) (hn : eta ≤ n) (hy : n / eta ≤ y) :
    n ≤ (2*eta)*y := by
  have h1 : 1 ≤ y := (Nat.div_pos hn he).trans_le hy
  have h2 : eta ≤ eta*y := by simpa using Nat.mul_le_mul_left eta h1
  calc
    n ≤ eta*y + (eta-1) := (Nat.div_le_iff_le_mul_add_pred he).mp hy
    _ ≤ eta*y + eta*y := Nat.add_le_add_left ((Nat.sub_le ..).trans h2) _
    _ = _ := by ring

end Erdos571.OddBucket
