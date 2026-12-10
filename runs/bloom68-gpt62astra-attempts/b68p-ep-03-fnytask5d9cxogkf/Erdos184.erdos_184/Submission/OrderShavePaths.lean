import Submission.OrderShaveEdges

/-! Trimming, closing, and paying paths using a separate edge reservoir. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V]

@[simp] theorem ed_cons_cons (a b : V) (t : List V) :
    ed (a::b::t) = insert s(a,b) (ed (b::t)) := by simp [ed,links]

omit [DecidableEq V] in
private theorem links_at (p : List V) (a : V) (t : List V) :
    links (p ++ a :: t) = links (p ++ [a]) ++ links (a :: t) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p => exact congrArg (List.cons s(x,y)) ih

theorem ed_at (p : List V) (a : V) (t : List V) :
    ed (p ++ a :: t) = ed (p ++ [a]) ∪ ed (a :: t) := by simp [ed,links_at p a t]

theorem card_ed (l : List V) : (ed l).card ≤ l.length-1 := by
  induction l with
  | nil => simp [ed,links]
  | cons x l ih => cases l with
    | nil => simp [ed,links]
    | cons y l =>
      rw [ed_cons_cons]; exact (Finset.card_insert_le ..).trans (by simp at ih ⊢; omega)

private theorem verts_of_on {l : List V} {T : Finset V} (hl : 2 ≤ l.length) (h : On (ed l) T) :
    ∀ v ∈ l, v ∈ T := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      have hab := h a b (by simp)
      by_cases hlen : 2 ≤ (b :: l).length
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv
        · exact hab.1
        exact ih hlen (fun x y he => h x y (by simp [he])) v hv
      · cases l with
        | nil => simpa using hab
        | cons c l => simp at hlen

private theorem first_clean (Z : Finset V) (l : List V) :
    (∀ v ∈ l, v ∈ Z) ∨ ∃ (pre : List V) (a : V) (tail : List V), l = pre ++ a :: tail ∧
      (∀ v ∈ pre, v ∈ Z) ∧ a ∉ Z := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x ∈ Z
    · rcases ih with h | ⟨pre,a,tail,he,hpre,ha⟩
      · exact Or.inl (by simpa [hx] using h)
      · exact Or.inr ⟨x::pre,a,tail,by simp [he],by simpa [hx] using hpre,ha⟩
    · exact Or.inr ⟨[],x,l,rfl,by simp,hx⟩

private theorem len_le_bad {Z : Finset V} {l : List V} (hn : l.Nodup) (h : ∀ v ∈ l, v ∈ Z) :
    l.length ≤ Z.card := by
  rw [← List.toFinset_card_of_nodup hn]
  exact card_le_card (fun v hv => h v (List.mem_toFinset.mp hv))

private theorem trim_ends {Z : Finset V} {l : List V} (hn : l.Nodup) (hl : 2*Z.card+1 < l.length) :
    ∃ pre a mid b post, l = pre ++ a :: (mid ++ b :: post) ∧ a ∉ Z ∧ b ∉ Z ∧
      pre.length ≤ Z.card ∧ post.length ≤ Z.card := by
  obtain h | ⟨pre,a,tail,rfl,hpre,ha⟩ := first_clean Z l
  · have := len_le_bad hn h; omega
  have hc := len_le_bad (List.nodup_append.mp hn).1 hpre
  have ht := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  have htail : Z.card < tail.length := by simp only [List.length_append,List.length_cons] at hl; omega
  obtain h | ⟨post,b,mid,he,hpost,hb⟩ := first_clean Z tail.reverse
  · have := len_le_bad (List.nodup_reverse.mpr ht) h; simp only [List.length_reverse] at this; omega
  · have hn' : (post ++ b::mid).Nodup := he ▸ List.nodup_reverse.mpr ht
    have hp := len_le_bad (List.nodup_append.mp hn').1 hpost
    have he' : tail = mid.reverse ++ b::post.reverse := by simpa using congrArg List.reverse he
    exact ⟨pre,a,mid.reverse,b,post.reverse,by rw [he'],ha,hb,hc,by simpa using hp⟩

/-- Interior of a closing path; its first and last edges must also be reserved. -/
def Connects (U : Finset V) (R : Ed V) (K : ℕ) (a b : V) : Prop :=
  ∃ r : List V, r ≠ [] ∧ r.Nodup ∧ (∀ v ∈ r, v ∈ U) ∧
    ed ((b :: r) ++ [a]) ⊆ R ∧ r.length+1 ≤ K

/-- Spend one unit for a cycle through the long clean subpath, or use none if the whole
path can be left within the trimming allowance. -/
theorem close_one {l : List V} {S U Z : Finset V} {R : Ed V} {K d : ℕ}
    (hn : l.Nodup) (hl : 2 ≤ l.length) (hon : On (ed l) (S \ U)) (hz : Z.card ≤ d)
    (conn : ∀ a ∈ S \ U, ∀ b ∈ S \ U, a ∉ Z → b ∉ Z → Connects U R K a b) :
    ∃ B ⊆ ed l, ∃ H ⊆ R, H.card ≤ K ∧ Pay (B ∪ H) 1 ∧ (ed l \ B).card ≤ 2*d+1 := by
  classical
  by_cases hlen : l.length ≤ 2*Z.card+1
  · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,
      by simpa using (Pay.empty (V := V)).mono (b := 1) (by decide),
      by simp only [sdiff_empty]; have := card_ed l; omega⟩
  obtain ⟨pre,a,mid,b,post,rfl,ha,hb,hpre,hpost⟩ := trim_ends (Z := Z) hn (by omega)
  let c := (a::mid) ++ [b]
  have hc : c.Nodup := by
    have ht := (List.nodup_append.mp hn).2.1
    change ((a :: mid) ++ b :: post).Nodup at ht
    have he : ((a :: mid) ++ [b]) ++ post = (a :: mid) ++ b :: post := by simp
    exact (List.nodup_append.mp (he.symm ▸ ht)).1
  have hm := verts_of_on hl hon
  have hcv : ∀ v ∈ c, v ∈ S \ U := by
    intro v hv; apply hm; simp [c] at hv ⊢; tauto
  obtain ⟨r,hr,hrn,hrU,hrE,hrK⟩ := conn a (hcv _ (by simp [c])) b (hcv _ (by simp [c])) ha hb
  let B := ed c
  let H := ed ((b::r) ++ [a])
  have hsplit : ed (pre ++ a :: (mid ++ b :: post)) = ed (pre ++ [a]) ∪ (B ∪ ed (b::post)) := by
    rw [ed_at pre a (mid ++ b :: post)]; change _ ∪ ed ((a::mid) ++ b :: post) = _; rw [ed_at (a::mid) b post]
  have hcycle : Circuit (B ∪ H) := by
    refine ⟨a,mid ++ b :: r,?_,?_,?_⟩
    · change ((a::mid) ++ b :: r).Nodup
      have he : c ++ r = (a::mid) ++ b :: r := by simp [c]
      rw [← he]; apply List.nodup_append.mpr; refine ⟨hc,hrn,?_⟩
      rintro v hv w hw rfl; exact (mem_sdiff.mp (hcv _ hv)).2 (hrU _ hw)
    · have : 0 < r.length := List.length_pos_iff.mpr hr
      simp only [List.length_append,List.length_cons]; omega
    · change B ∪ H = ed (((a::mid) ++ b :: r) ++ [a])
      rw [List.append_assoc]; exact (ed_at (a::mid) b (r++[a])).symm
  refine ⟨B,by rw [hsplit]; exact subset_union_right.trans' subset_union_left,
    H,hrE,(card_ed _).trans (by simp [H] at *; omega),Pay.cycle hcycle,?_⟩
  rw [hsplit]
  have hsub : (ed (pre ++ [a]) ∪ (B ∪ ed (b::post))) \ B ⊆ ed (pre ++ [a]) ∪ ed (b::post) := by
    intro e; simp; tauto
  have h1 := card_ed (pre++[a]); have h2 := card_ed (b :: post)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel] at h1 h2
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- Thread used reservoir edges through the inductive path certificate.  The output may
include further reservoir edges, but it never includes a previously used one. -/
theorem pay_paths {Q R : Ed V} {k : ℕ} {P : List (List V)} {K T M : ℕ}
    (hp : Paths Q k P) (hsep : Disjoint Q R)
    (close : ∀ D : Ed V, D.card ≤ M → ∀ l ∈ P,
      ∃ B ⊆ ed l, ∃ H ⊆ R \ D, H.card ≤ K ∧ Pay (B ∪ H) 1 ∧ (ed l \ B).card ≤ T)
    (D : Ed V) (hcap : D.card + P.length*K ≤ M) :
    ∃ G ⊆ Q ∪ (R \ D), Pay G (k+P.length) ∧ (Q \ G).card ≤ P.length*T := by
  induction hp generalizing D with
  | paid h => exact ⟨_,subset_union_left,by simpa using h,by simp⟩
  | @cons E k P l hn hl hd h ih =>
    obtain ⟨B,hB,H,hH,hK,hpay,hT⟩ := close D (by omega) l (by simp)
    have hd' : Disjoint E R := hsep.mono_left subset_union_right
    have hc : (D ∪ H).card + P.length*K ≤ M := by
      have := card_union_le D H; simp only [List.length_cons,Nat.succ_mul] at hcap; omega
    obtain ⟨G,hG,hpay',hT'⟩ := ih hd' (fun D hD l hl => close D hD l (List.mem_cons_of_mem _ hl)) (D ∪ H) hc
    have hBG : Disjoint (B ∪ H) G := by
      rw [Finset.disjoint_left]; intro e he heg
      rcases mem_union.mp (hG heg) with hE | hRD
      · rcases mem_union.mp he with hb | hh
        · exact Finset.disjoint_left.mp hd (hB hb) hE
        · exact Finset.disjoint_left.mp hd' hE (mem_sdiff.mp (hH hh)).1
      · rcases mem_union.mp he with hb | hh
        · exact Finset.disjoint_left.mp hsep (mem_union_left _ (hB hb)) (mem_sdiff.mp hRD).1
        · exact (mem_sdiff.mp hRD).2 (mem_union_right _ hh)
    refine ⟨(B ∪ H) ∪ G,?_,(hpay.add hpay' hBG).mono (by simp; omega),?_⟩
    · intro e he; rcases mem_union.mp he with h | h
      · rcases mem_union.mp h with hb | hh
        · exact mem_union_left _ (mem_union_left _ (hB hb))
        · exact mem_union_right _ (hH hh)
      · rcases mem_union.mp (hG h) with hE | hRD
        · exact mem_union_left _ (mem_union_right _ hE)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hRD).1,fun hd => (mem_sdiff.mp hRD).2 (mem_union_left _ hd)⟩)
    · have hs : (ed l ∪ E) \ ((B ∪ H) ∪ G) ⊆ (ed l \ B) ∪ (E \ G) := by intro e; simp; tauto
      exact (card_le_card hs).trans ((card_union_le _ _).trans (by simp only [List.length_cons,Nat.succ_mul]; omega))

/-- Recover the support information for an individual path from the certificate. -/
theorem paths_info {Q : Ed V} {k : ℕ} {P : List (List V)} (hp : Paths Q k P) :
    ∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length ∧ ed l ⊆ Q := by
  induction hp with
  | paid h => simp
  | cons l hn hl hd h ih =>
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hn,hl,subset_union_left⟩
    · obtain ⟨a,b,c⟩ := ih _ hq; exact ⟨a,b,c.trans subset_union_right⟩

end EG.OrderTools
