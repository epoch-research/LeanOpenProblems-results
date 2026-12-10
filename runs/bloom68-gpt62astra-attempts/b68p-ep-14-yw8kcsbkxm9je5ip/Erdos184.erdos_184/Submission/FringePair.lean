import Submission.FringeChop

/-!
# Matching short fringe paths

Record a path's ordered pair of endpoint indices. A path with equal indices
forms a job on its own. Among the others, two vertex-disjoint paths with the
same pair form a job. In each residual class, any one member hits every
member, so the degree bound controls the size of the entire class.
-/

namespace EG184.Local.FringeConstruction

private def key (idx : ℕ → ℕ) (p : Word) := (idx (p.headD 0), idx (p.getLastD 0))

private def Jammed (idx : ℕ → ℕ) (R : List Word) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, key idx p = key idx q → ¬Disjoint p.toFinset q.toFinset

private lemma self_meets (p : Word) (h : 2 ≤ p.length) : ¬Disjoint p.toFinset p.toFinset := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < p.length)
  exact Finset.not_disjoint_iff.mpr ⟨v,List.mem_toFinset.mpr hv,List.mem_toFinset.mpr hv⟩

/-- Greedy matching maintains both an exact path permutation and the
pairwise intersection invariant on every residual index class. -/
private lemma match_paths {V T : Finset ℕ} {idx tag : ℕ → ℕ} (P : List Word)
    (hp : ∀ p ∈ P, GoodPath V T p)
    (hsame : ∀ x ∈ T, ∀ y ∈ T, idx x = idx y → tag x = tag y) :
    ∃ (J : List Job) (R : List Word), (∀ j ∈ J, j.Good V T tag) ∧
      (jobWords J ++ R).Perm P ∧ Jammed idx R := by
  induction P with
  | nil => exact ⟨[],[],by simp,.refl _,by simp [Jammed]⟩
  | cons p P ih =>
    obtain ⟨J,R,hJ,perm,jam⟩ := ih (fun q hq => hp q (.tail _ hq))
    have gp := hp p List.mem_cons_self
    by_cases hsingle : idx (p.headD 0) = idx (p.getLastD 0)
    · exact ⟨.one p :: J,R,List.forall_mem_cons.mpr ⟨⟨gp,hsame _ gp.source _ gp.target hsingle⟩,hJ⟩,
        perm.cons p,jam⟩
    by_cases partner : ∃ q ∈ R, key idx p = key idx q ∧ Disjoint p.toFinset q.toFinset
    · obtain ⟨q,hq,he,hd⟩ := partner
      have gq := hp q (.tail _ (perm.subset (List.mem_append_right _ hq)))
      have good : (Job.two p q).Good V T tag := ⟨gp,gq,hd,.inl
        ⟨hsame _ gp.source _ gq.source (congrArg Prod.fst he),
         hsame _ gp.target _ gq.target (congrArg Prod.snd he)⟩⟩
      have hr : (q :: (jobWords J ++ R.erase q)).Perm (jobWords J ++ R) :=
        List.perm_middle.symm.trans ((List.perm_cons_erase hq).symm.append_left (jobWords J))
      exact ⟨.two p q :: J,R.erase q,List.forall_mem_cons.mpr ⟨good,hJ⟩,(hr.trans perm).cons p,
        fun u hu v hv => jam u (List.erase_subset hu) v (List.erase_subset hv)⟩
    · refine ⟨J,p :: R,hJ,List.perm_middle.trans (perm.cons p),?_⟩
      intro u hu v hv he hd
      rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hv with hv | hv
      · subst u; subst v; exact self_meets p gp.path.1 hd
      · subst u; exact partner ⟨v,hv,he,hd⟩
      · subst v; exact partner ⟨u,hu,he.symm,hd.symm⟩
      · exact jam u hu v hv he hd

private lemma length_by_key {ι : Type*} [DecidableEq ι] (f : Word → ι) (I : Finset ι)
    (R : List Word) (hf : ∀ p ∈ R, f p ∈ I) :
    R.length = ∑ i ∈ I, R.countP (fun p => f p = i) := by
  induction R with
  | nil => simp
  | cons p R ih =>
    have h := ih (fun q hq => hf q (.tail _ hq))
    simp only [List.length_cons, List.countP_cons, decide_eq_true_eq, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos (hf p List.mem_cons_self), h]

/-- Union bound over the vertices of a hitting set. Counts on lists work
with multiplicity and hence need no separate path-level nodup proof. -/
private lemma count_hit (S : Finset ℕ) (f : Word → Prop) [DecidablePred f] (R : List Word)
    (hh : ∀ p ∈ R, f p → ∃ v ∈ S, v ∈ p) :
    R.countP (fun p => f p) ≤ ∑ v ∈ S, visits R v := by
  induction R with
  | nil => simp [visits]
  | cons p R ih =>
    have htail := ih (fun q hq => hh q (.tail _ hq))
    simp only [visits_cons, List.countP_cons, decide_eq_true_eq, Finset.sum_add_distrib]
    by_cases h : f p
    · obtain ⟨v,hv,hp⟩ := hh p List.mem_cons_self h
      have hone : 1 ≤ ∑ u ∈ S, if u ∈ p then 1 else 0 := by
        simpa only [if_pos hp] using
          (Finset.single_le_sum_of_canonicallyOrdered (f := fun u => if u ∈ p then 1 else 0) hv)
      rw [if_pos h]; omega
    · rw [if_neg h]; omega

private lemma jammed_bound {V T : Finset ℕ} {idx : ℕ → ℕ} {k b d : ℕ} (R : List Word)
    (hg : ∀ p ∈ R, GoodPath V T p ∧ p.length ≤ k+1) (jam : Jammed idx R)
    (hidx : ∀ x ∈ T, idx x < b) (hv : ∀ v, visits R v ≤ d) :
    R.length ≤ b*b*((k+1)*d) := by
  let I := Finset.range b ×ˢ Finset.range b
  have hI (p : Word) (hp : p ∈ R) : key idx p ∈ I := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (hidx _ (hg p hp).1.source),Finset.mem_range.mpr (hidx _ (hg p hp).1.target)⟩
  have fiber (i : ℕ × ℕ) : R.countP (fun p => key idx p = i) ≤ (k+1)*d := by
    by_cases h : ∃ p ∈ R, key idx p = i
    · obtain ⟨p,hp,hi⟩ := h
      calc
        _ ≤ ∑ v ∈ p.toFinset, visits R v := count_hit _ (fun q => key idx q = i) R (by
          intro q hq hqi
          obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp (jam p hp q hq (hi.trans hqi.symm))
          exact ⟨v,hv,List.mem_toFinset.mp hw⟩)
        _ ≤ ∑ _v ∈ p.toFinset, d := Finset.sum_le_sum fun v _ => hv v
        _ = p.toFinset.card * d := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (hg p hp).2)
    · have hz : R.countP (fun p => key idx p = i) = 0 := List.countP_eq_zero.mpr
        (fun p hp he => h ⟨p,hp,of_decide_eq_true he⟩)
      omega
  calc
    _ = ∑ i ∈ I, R.countP (fun p => key idx p = i) := length_by_key _ _ _ hI
    _ ≤ ∑ _i ∈ I, (k+1)*d := Finset.sum_le_sum fun i _ => fiber i
    _ = _ := by simp [I]

private lemma short_mass {k : ℕ} (R : List Word) (h : ∀ p ∈ R, p.length ≤ k+1) :
    (R.flatMap wordEdges).length ≤ R.length*k := by
  induction R with
  | nil => simp
  | cons p R ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q hq => h q (.tail _ hq))
    rw [List.flatMap_cons, List.length_append, edges_length, List.length_cons, Nat.succ_mul]; omega

/-- Convert short terminal paths of a bounded-degree graph to jobs. Besides
the edges lost at the cuts, only the jammed paths are paid for singly. -/
theorem ShortPaths.prepare {V T : Finset ℕ} {idx tag : ℕ → ℕ} {B : Edges} {P : List Word}
    {k n b d : ℕ} (s : ShortPaths V T B P k n) (hdeg : ∀ v, degree B v ≤ d)
    (hidx : ∀ x ∈ T, idx x < b) (hsame : ∀ x ∈ T, ∀ y ∈ T, idx x = idx y → tag x = tag y) :
    ∃ J : List Job, Prepared V T tag B J (2*n) d (4*n + b*b*((k+1)*d)*k) := by
  obtain ⟨J,R,hJ,perm,jam⟩ := match_paths P (fun p hp => (s.good p hp).1) hsame
  have he : (jobList J ++ R.flatMap wordEdges).Perm (P.flatMap wordEdges) := by
    simpa only [List.flatMap_append] using perm.flatMap_right wordEdges
  have hn := (List.nodup_append.mp (he.nodup_iff.mpr s.nodup)).1
  have hsub : jobEdges J ⊆ B := fun _ hm => s.sub (List.mem_toFinset.mpr
    (he.subset (List.mem_append_left _ (List.mem_toFinset.mp hm))))
  have hgR (p : Word) (hp : p ∈ R) := s.good p (perm.subset (List.mem_append_right _ hp))
  have hv (v : ℕ) : visits (jobWords J) v + visits R v ≤ d := by
    have hcount := perm.countP_eq (fun p => decide (v ∈ p))
    rw [List.countP_append] at hcount
    change (jobWords J).countP _ + R.countP _ ≤ d
    rw [hcount]
    exact (visits_le_degree (fun p hp => (s.good p hp).1.path.1) s.nodup s.sub v).trans (hdeg v)
  have hlen := perm.length_eq
  rw [List.length_append] at hlen
  refine ⟨J,⟨hJ,hn,hsub,by have := s.count; omega,?_,?_⟩⟩
  · intro v
    have h := ends_le_visits (jobWords J)
      (fun p hp => (s.good p (perm.subset (List.mem_append_left _ hp))).1.path) v
    have := hv v
    change ((jobWords J).flatMap Lovasz.endpoints).count v ≤ d
    omega
  · have hR := jammed_bound R hgR jam hidx (fun v => (Nat.le_add_left ..).trans (hv v))
    have hrem := (short_mass R (fun p hp => (hgR p hp).2)).trans (Nat.mul_le_mul_right k hR)
    have hmass := s.mass
    have hsum := he.length_eq
    rw [List.length_append] at hsum
    have hw := Finset.card_sdiff_add_card_eq_card hsub
    rw [show (jobEdges J).card = (jobList J).length from List.toFinset_card_of_nodup hn] at hw
    exact (cost_le_card _).trans (by omega)

end EG184.Local.FringeConstruction
