import Submission.Jobs

/-!
# Short terminal paths in the fringe

Split a Lovász path after every `k` edges, sharing the cut vertex but no
edge. Since the terminals cover every edge, getting terminal ends then
costs at most the first and the last edge of each piece.
-/

namespace EG184.Local.FringeConstruction

theorem edges_length (w : Word) : (wordEdges w).length = w.length - 1 := by
  simp [Lovasz.edges, List.length_zipWith]

private lemma subpath {V : Finset ℕ} {p w : Word} (hp : p.Sublist w)
    (hw : Lovasz.IsPathWord V w) (hlen : 2 ≤ p.length) : Lovasz.IsPathWord V p :=
  ⟨hlen, hp.nodup hw.2.1, fun v hv => hw.2.2 v (hp.subset hv)⟩

private lemma split_edges (w : Word) (k : ℕ) :
    wordEdges (w.take (k+1)) ++ wordEdges (w.drop k) = wordEdges w := by
  induction k generalizing w with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      cases w with
      | nil => cases k <;> rfl
      | cons b w => exact congrArg (s(a,b) :: ·) (ih (b :: w))

/-- Each cut, except possibly the final piece, pays for itself with `k` edges. -/
private lemma split_word {V : Finset ℕ} {k : ℕ} (hk : 0 < k) (w : Word)
    (hw : Lovasz.IsPathWord V w) :
    ∃ S : List Word, (∀ p ∈ S, Lovasz.IsPathWord V p ∧ p.length ≤ k+1) ∧
      S.flatMap wordEdges = wordEdges w ∧ k * S.length ≤ k + (wordEdges w).length := by
  by_cases h : w.length ≤ k+1
  · exact ⟨[w],by simpa using And.intro hw h,by simp,by simp⟩
  · let p := w.take (k+1)
    let r := w.drop k
    have hp : p.length = k+1 := by simp [p, Nat.min_eq_left (by omega : k+1 ≤ w.length)]
    have hr : r.length = w.length - k := List.length_drop
    have hlt : r.length < w.length := by omega
    obtain ⟨S,hS,he,hc⟩ := split_word hk r (subpath (List.drop_sublist ..) hw (by omega))
    refine ⟨p :: S, List.forall_mem_cons.mpr ⟨⟨subpath (List.take_sublist ..) hw (by omega),hp.le⟩,hS⟩,?_,?_⟩
    · rw [List.flatMap_cons, he]; exact split_edges w k
    · rw [edges_length, hr] at hc
      rw [List.length_cons, Nat.mul_succ, edges_length]; omega
termination_by w.length

private lemma split_paths {V : Finset ℕ} {k : ℕ} (hk : 0 < k) (D : List Word)
    (hD : ∀ w ∈ D, Lovasz.IsPathWord V w) :
    ∃ S : List Word, (∀ p ∈ S, Lovasz.IsPathWord V p ∧ p.length ≤ k+1) ∧
      S.flatMap wordEdges = D.flatMap wordEdges ∧
      k * S.length ≤ k * D.length + (D.flatMap wordEdges).length := by
  induction D with
  | nil => exact ⟨[],by simp, rfl, by simp⟩
  | cons w D ih =>
    obtain ⟨S,hS,he,hc⟩ := split_word hk w (hD w List.mem_cons_self)
    obtain ⟨L,hL,hf,hd⟩ := ih (fun p hp => hD p (.tail _ hp))
    exact ⟨S ++ L, List.forall_mem_append.mpr ⟨hS,hL⟩,by simp [he,hf],by
      simp only [List.length_append, List.length_cons, List.flatMap_cons, Nat.mul_add, Nat.mul_succ]
      omega⟩

private lemma edges_snoc (a : ℕ) (l : Word) (b : ℕ) :
    wordEdges ((a :: l) ++ [b]) = wordEdges (a :: l) ++ [s((a :: l).getLastD 0,b)] := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => exact congrArg (s(a,c) :: ·) (ih c)

private lemma terminal_of_cover {T : Finset ℕ} {x y : ℕ}
    (h : ∃ v ∈ T, v ∈ s(x,y)) : x ∈ T ∨ y ∈ T := by
  obtain ⟨v,hv,hm⟩ := h
  rcases Sym2.mem_iff.mp hm with rfl | rfl
  · exact .inl hv
  · exact .inr hv

private lemma cut_left {T : Finset ℕ} (w : Word) (hlen : 2 ≤ w.length)
    (hc : ∀ e ∈ wordEdges w, ∃ v ∈ T, v ∈ e) :
    ∃ p : Word, p.Sublist w ∧ (wordEdges p).Sublist (wordEdges w) ∧
      p ≠ [] ∧ p.headD 0 ∈ T ∧ (wordEdges w).length ≤ (wordEdges p).length + 1 := by
  by_cases h : w.headD 0 ∈ T
  · exact ⟨w,.refl _,.refl _,fun e => by simp [e] at hlen,h,by omega⟩
  · cases w with
    | nil => simp at hlen
    | cons a w =>
      cases w with
      | nil => simp at hlen
      | cons b l =>
        have hb := (terminal_of_cover (hc s(a,b) List.mem_cons_self)).resolve_left h
        exact ⟨b :: l,(List.Sublist.refl _).cons _,(List.Sublist.refl _).cons _,by simp,hb,le_rfl⟩

private lemma cut_right {T : Finset ℕ} (w : Word) (hne : w ≠ []) (hh : w.headD 0 ∈ T)
    (hc : ∀ e ∈ wordEdges w, ∃ v ∈ T, v ∈ e) :
    ∃ p : Word, p.Sublist w ∧ (wordEdges p).Sublist (wordEdges w) ∧
      p.headD 0 ∈ T ∧ p.getLastD 0 ∈ T ∧ (wordEdges w).length ≤ (wordEdges p).length + 1 := by
  by_cases h : w.getLastD 0 ∈ T
  · exact ⟨w,.refl _,.refl _,hh,h,by omega⟩
  · obtain ⟨l,b,hl⟩ := (List.eq_nil_or_concat w).resolve_left hne
    rw [List.concat_eq_append] at hl; subst w
    rw [List.getLastD_concat] at h
    cases l with
    | nil => exact (h hh).elim
    | cons a l =>
      have he := edges_snoc a l b
      have he' : s((a :: l).getLastD 0,b) ∈ wordEdges ((a :: l) ++ [b]) := he ▸ List.mem_concat_self
      exact ⟨a :: l,List.sublist_append_left ..,he ▸ List.sublist_append_left ..,hh,
        (terminal_of_cover (hc _ he')).resolve_right h,by rw [he]; simp⟩

/-- Trivial trimmed words are omitted. The mass estimate includes the
case where the entire piece disappears. -/
private lemma trim_paths {V T : Finset ℕ} {k : ℕ} (S : List Word)
    (hS : ∀ p ∈ S, Lovasz.IsPathWord V p ∧ p.length ≤ k+1)
    (hc : ∀ e ∈ S.flatMap wordEdges, ∃ v ∈ T, v ∈ e) :
    ∃ P : List Word, (∀ p ∈ P, GoodPath V T p ∧ p.length ≤ k+1) ∧
      (P.flatMap wordEdges).Sublist (S.flatMap wordEdges) ∧ P.length ≤ S.length ∧
      (S.flatMap wordEdges).length ≤ (P.flatMap wordEdges).length + 2 * S.length := by
  induction S with
  | nil => exact ⟨[],by simp,.refl _,le_rfl,by simp⟩
  | cons w S ih =>
    obtain ⟨P,hP,hsub,hcount,hmass⟩ := ih (fun p h => hS p (.tail _ h))
      (fun _ he => hc _ (List.mem_append_right _ he))
    obtain ⟨hw,hk⟩ := hS w List.mem_cons_self
    have covered (e : Edge) (he : e ∈ wordEdges w) := hc e (List.mem_append_left _ he)
    obtain ⟨q,hqw,heq,hne,hx,hl⟩ := cut_left w hw.1 covered
    obtain ⟨p,hpq,hep,hs,ht,hr⟩ := cut_right q hne hx (fun e h => covered e (heq.subset h))
    have hp := hpq.trans hqw
    by_cases hlen : 2 ≤ p.length
    · refine ⟨p :: P,List.forall_mem_cons.mpr ⟨⟨⟨subpath hp hw hlen, hs, ht⟩,hp.length_le.trans hk⟩,hP⟩,
        (hep.trans heq).append hsub,Nat.succ_le_succ hcount,?_⟩
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    · refine ⟨P,hP,hsub.trans (List.sublist_append_right ..),by simp only [List.length_cons]; omega,?_⟩
      rw [edges_length p] at hr
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- Certificate before endpoint-index matching. The difference in edge
mass pays for both cuts on every short segment. -/
structure ShortPaths (V T : Finset ℕ) (B : Edges) (P : List Word) (k n : ℕ) : Prop where
  good : ∀ p ∈ P, GoodPath V T p ∧ p.length ≤ k+1
  nodup : (P.flatMap wordEdges).Nodup
  sub : (P.flatMap wordEdges).toFinset ⊆ B
  count : P.length ≤ 2*n
  mass : B.card ≤ (P.flatMap wordEdges).length + 4*n

theorem short_terminal_paths {V T : Finset ℕ} {B : Edges} {k n : ℕ} (hk : 0 < k)
    (hV : V.card ≤ n) (hB : B.card ≤ k*n) (hs : Supported V B) (hl : Loopless B) (hc : Covers T B) :
    ∃ P : List Word, ShortPaths V T B P k n := by
  obtain ⟨D,hD,he,hbound⟩ := Lovasz.path_partition V B hs hl
  have hd : D.length ≤ n := by
    have := Finset.card_filter_le V (fun x => Even (Lovasz.degree B x)); omega
  have hlen : (D.flatMap wordEdges).length = B.card := congrArg Multiset.card he
  have hn : (D.flatMap wordEdges).Nodup := Multiset.coe_nodup.mp (he ▸ B.nodup)
  have hmem (e : Edge) : e ∈ D.flatMap wordEdges ↔ e ∈ B := by
    change e ∈ (↑(D.flatMap wordEdges) : Multiset Edge) ↔ e ∈ B.val; rw [he]
  obtain ⟨S,hS,hes,hcs⟩ := split_paths hk D hD
  have hsc : S.length ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have := Nat.mul_le_mul_left k hd
    rw [hlen] at hcs
    rw [Nat.two_mul, Nat.mul_add]; omega
  obtain ⟨P,hP,hsub,hcount,hmass⟩ := trim_paths S hS (fun e h => hc e ((hmem e).mp (hes ▸ h)))
  rw [hes] at hsub hmass
  exact ⟨P,⟨hP,hsub.nodup hn,fun e h => (hmem e).mp (hsub.subset (List.mem_toFinset.mp h)),
    hcount.trans hsc,by omega⟩⟩

/-- Number of paths meeting a vertex (not just those ending there). -/
def visits (P : List Word) (v : ℕ) : ℕ := P.countP fun p => v ∈ p

lemma visits_cons (p : Word) (P : List Word) (v : ℕ) :
    visits (p :: P) v = visits P v + if v ∈ p then 1 else 0 := by
  simp [visits, List.countP_cons]

private lemma incident_of_mem {v : ℕ} (w : Word) (hl : 2 ≤ w.length) (hv : v ∈ w) :
    ∃ e ∈ wordEdges w, v ∈ e := by
  induction w using List.twoStepInduction with
  | nil => simp at hl
  | singleton _ => simp at hl
  | cons_cons a b w _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨s(v,b),List.mem_cons_self,Sym2.mem_mk_left ..⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨s(a,v),List.mem_cons_self,Sym2.mem_mk_right ..⟩
    have h := List.length_pos_of_mem hv
    obtain ⟨e,he,hm⟩ := ih b (by simp only [List.length_cons]; omega) (.tail _ hv)
    exact ⟨e,.tail _ he,hm⟩

private lemma visits_le_incidence (P : List Word) (v : ℕ) (hP : ∀ p ∈ P, 2 ≤ p.length) :
    visits P v ≤ (P.flatMap wordEdges).countP (fun e => v ∈ e) := by
  induction P with
  | nil => simp [visits]
  | cons p P ih =>
    have htail := ih (fun q h => hP q (.tail _ h))
    rw [visits_cons, List.flatMap_cons, List.countP_append]
    by_cases h : v ∈ p
    · obtain ⟨e,he,hm⟩ := incident_of_mem p (hP p List.mem_cons_self) h
      have hpos : 0 < (wordEdges p).countP (fun e => v ∈ e) :=
        List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hm⟩
      rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- Each visit has an incident edge, and these edges are distinct across paths. -/
lemma visits_le_degree {P : List Word} {B : Edges} (hP : ∀ p ∈ P, 2 ≤ p.length)
    (hn : (P.flatMap wordEdges).Nodup) (hs : (P.flatMap wordEdges).toFinset ⊆ B) (v : ℕ) :
    visits P v ≤ degree B v := calc
  _ ≤ (P.flatMap wordEdges).countP (fun e => v ∈ e) := visits_le_incidence P v hP
  _ = degree (P.flatMap wordEdges).toFinset v := by
    change _ = ((P.flatMap wordEdges).toFinset.filter (v ∈ ·)).card
    rw [List.countP_eq_length_filter, List.filter_toFinset,
      List.toFinset_card_of_nodup (List.Nodup.filter _ hn)]
  _ ≤ _ := Finset.card_le_card (Finset.filter_subset_filter _ hs)

private lemma endpoints_sublist (p : Word) (hl : 2 ≤ p.length) : (Lovasz.endpoints p).Sublist p := by
  cases p with
  | nil => simp at hl
  | cons a p =>
    cases p with
    | nil => simp at hl
    | cons b p =>
      simpa only [Lovasz.endpoints, List.headD_cons, List.getLastD_cons] using
        (List.singleton_sublist.mpr (List.getLastD_mem_cons (l := p) (a := b))).cons_cons a

lemma ends_le_visits {V : Finset ℕ} (P : List Word) (hP : ∀ p ∈ P, Lovasz.IsPathWord V p) (v : ℕ) :
    (P.flatMap Lovasz.endpoints).count v ≤ visits P v := by
  induction P with
  | nil => simp [visits]
  | cons p P ih =>
    have htail := ih (fun q h => hP q (.tail _ h))
    have hp := hP p List.mem_cons_self
    have he := (endpoints_sublist p hp.1).count_le v
    rw [List.flatMap_cons, List.count_append, visits_cons]
    by_cases h : v ∈ p
    · have := List.nodup_iff_count_le_one.mp hp.2.1 v
      rw [if_pos h]; omega
    · rw [List.count_eq_zero_of_not_mem h] at he
      rw [if_neg h]; omega

end EG184.Local.FringeConstruction
