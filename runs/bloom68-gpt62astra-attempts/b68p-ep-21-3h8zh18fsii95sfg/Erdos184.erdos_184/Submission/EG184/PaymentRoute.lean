import Submission.EG184.PaymentSetup
import Submission.EG184.BulkSchedule

/-! # Greedy routing with the bin oracle

We reuse the exact-edge bulk ledger. Its cap counts only strict interiors;
current tips may be saturated. All remaining tip incidences are already
reserved in the degree invariant. The cap `k^60` leaves a wide margin in
the bin oracle's budget, including the local support exclusions.
-/

open SimpleGraph Finset
namespace EG184.Payment
variable {V : Type*} [Fintype V]

private theorem oracle_room {k n a b d : ℕ} (hk : 10000 ≤ k) (hn : n ≤ k^100)
    (ha : a*k^60 ≤ n*(4*k^2+2)) (hb : b ≤ 2*k^60+k^60*(4*k^2+2)) (hd : d ≤ 4*k^60) :
    a+b+d < k^80 := by
  have hk1 : 1 ≤ k := by omega
  have hm : 4*k^2+2 ≤ 6*k^2 := by have := one_le_pow₀ hk1 (n := 2); omega
  have ha' : a ≤ 6*k^42 := Nat.le_of_mul_le_mul_right (c := k^60) (by
    calc a*k^60 ≤ n*(4*k^2+2) := ha
         _ ≤ k^100*(6*k^2) := Nat.mul_le_mul hn hm
         _ = (6*k^42)*k^60 := by ring) (by positivity)
  have hb' : k^60*(4*k^2+2) ≤ 6*k^62 := (Nat.mul_le_mul_left _ hm).trans_eq (by ring)
  have h₁ : k^42 ≤ k^62 := pow_le_pow_right₀ hk1 (by decide)
  have h₂ : k^60 ≤ k^62 := pow_le_pow_right₀ hk1 (by decide)
  calc a+b+d ≤ 18*k^62 := by omega
       _ < k*k^62 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
       _ = k^63 := (pow_succ' k 62).symm
       _ ≤ _ := pow_le_pow_right₀ hk1 (by decide)

open Classical in
private theorem can_route {J : SimpleGraph V} {B : Finset V} {k n : ℕ}
    (hk : 10000 ≤ k) (hn : n ≤ k^100) (oracle : Oracle J k B) :
    Bulk.CanRoute J B (k^60) (4*k^2+2) n := by
  classical
  intro r e s L hL x y hx hy
  let S := Bulk.saturated s.load (k^60)
  let F := (S ∪ L) \ {x,y}
  have hs : S.card*k^60 ≤ n*(4*k^2+2) := (Bulk.saturated_mass ..).trans
    ((Nat.le_add_right _ _).trans s.mass)
  have hf : F.card ≤ S.card+L.card := (card_le_card sdiff_subset).trans (card_union_le ..)
  have hroom := oracle_room hk hn hs hL s.maxDeg
  obtain ⟨p,hp,hl,hB,hu⟩ := oracle F s.used (by omega) (mem_sdiff.mpr ⟨hx,by simp [F]⟩)
    (mem_sdiff.mpr ⟨hy,by simp [F]⟩)
  refine ⟨p,hp,hl,fun z hz ↦ (mem_sdiff.mp (hB z hz)).1,?_,hu⟩
  intro z hz
  obtain ⟨hm,hx',hy'⟩ := Bulk.mem_inner.mp hz
  have hnot : z ∉ S ∪ L := fun hh ↦ (mem_sdiff.mp (hB z hm)).2 (mem_sdiff.mpr ⟨hh, by simp [hx',hy']⟩)
  exact ⟨fun h ↦ hnot (mem_union_right _ h),lt_of_not_ge (fun h ↦ hnot (mem_union_left _ (Bulk.mem_saturated.mpr h)))⟩

open Classical in
/-- Close the wrapped paths in one class. The returned finset consists of
exactly the spent bin edges, each used with multiplicity one. -/
theorem route_jobs {J : SimpleGraph V} {B : Finset V} {k : ℕ} (hk : 10000 ≤ k)
    (oracle : Oracle J k B) (jobs : List (Job V)) (hj : ∀ j ∈ jobs, j.Fits B)
    (ho : ∀ j ∈ jobs, j.segs.length = 1) (hn : jobs.length ≤ k^100)
    (he : ∀ v, (jobEnds jobs).count v ≤ 2*k^50) :
    ∃ U ⊆ J.edgeFinset ∩ B.sym2, cost (jobEdges jobs + U.val) ≤ jobs.length := by
  classical
  let T := k^60
  let M := 4*k^2+2
  have hk1 : 1 ≤ k := by omega
  have hT : 1 ≤ T := one_le_pow₀ hk1
  have hc : k^50 ≤ T := pow_le_pow_right₀ hk1 (by decide)
  have hsize : jobSize jobs = jobs.length := by
    clear hn hj he
    induction jobs with
    | nil => rfl
    | cons j js ih => rw [Bulk.jobSize_cons,ho j (by simp),ih (fun i hi ↦ ho i (List.mem_cons_of_mem _ hi)),List.length_cons]; omega
  have route : Bulk.CanRoute J B T M (jobSize jobs) := can_route hk (hsize ▸ hn) oracle
  have live (j) (hj' : j ∈ jobs) : Bulk.Live j B T M := Bulk.live_of_fits (hj j hj') ((ho _ hj').le.trans hT)
  let s := Bulk.Ledger.initial J B T M (jobSize jobs) (jobEnds jobs) (fun v ↦ (he v).trans (Nat.mul_le_mul_left 2 hc))
  obtain ⟨u,d,hu,hpaid⟩ := Bulk.schedule route jobs live s
  have hem : s.used.edgeFinset = ∅ := by ext z; simp [mem_edgeFinset,show s.used = ⊥ from rfl]
  have heq : u.used.edgeFinset.val = d := by simpa only [hem, empty_val, zero_add] using hu
  refine ⟨u.used.edgeFinset,subset_inter (edgeFinset_mono u.sub) ?_, heq ▸ hpaid⟩
  intro z
  induction z using Sym2.ind with
  | h x y => exact fun h ↦ mk_mem_sym2_iff.mpr (u.inside x y (mem_edgeFinset.mp h))

end EG184.Payment
