import Submission.EG.One

/-! The quotient is the image under a vertex relabeling. Its inverse on edges
is not a vertex map: the neighbor of the aggregate determines the old port. -/
namespace EG.Proxy

/-- Decode one quotient edge. Only an endpoint equal to `p` is changed. -/
def decode (p : ℕ) (port : ℕ → ℕ) : Edge → Edge :=
  Sym2.lift ⟨fun x y => s(if x = p then port y else x, if y = p then port x else y),
    fun _ _ => Sym2.eq_swap⟩

@[simp] theorem decode_mk (p : ℕ) (port : ℕ → ℕ) (x y : ℕ) :
    decode p port s(x,y) = s(if x = p then port y else x, if y = p then port x else y) := rfl

theorem decode_fixed {e : Edge} {p : ℕ} (port : ℕ → ℕ) (h : p ∉ e) : decode p port e = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx : x ≠ p := fun he => h (he ▸ Sym2.mem_mk_left ..)
    have hy : y ≠ p := fun he => h (he ▸ Sym2.mem_mk_right ..)
    simp [hx, hy]

/-- Local facts about the quotient needed when cutting and lifting cycles. -/
structure Geometry (B L Z : VSet) (F Q : Edges) (p : ℕ) (port : ℕ → ℕ) : Prop where
  disj : Disjoint L B
  contact : ∀ {x}, s(x,p) ∈ Q → x ∈ L ∧ port x ∈ B \ Z ∧ s(x,port x) ∈ F
  private_vertex : ∀ {e}, e ∈ Q → ∀ {v}, v ∈ e → v ∈ B → v ≠ p → v ∈ Z

private theorem orient {L B F} (hc : Across L B F) {e : Edge} (he : e ∈ F) :
    ∃ x ∈ L, ∃ v ∈ B, s(x,v) ∈ F ∧ e = s(x,v) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases hc he with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨x, hx, y, hy, he, rfl⟩
    · exact ⟨y, hy, x, hx, Sym2.eq_swap ▸ he, Sym2.eq_swap⟩

/-- Fix the proxy graph *before* the exterior graph is supplied. Decoding is
injective on the whole exterior-plus-proxy graph, with the indicated image. -/
theorem quotient {B L Z : VSet} {F : Edges} {p : ℕ} (hp : p ∈ B \ Z)
    (hd : Disjoint L B) (hc : Across L B F)
    (one : ∀ x ∈ L, (nbr F x (B \ Z)).card ≤ 1) :
    ∃ (port : ℕ → ℕ) (J : Edges), Across L (insert p Z) J ∧ J.card ≤ F.card ∧
      ∀ (T : VSet) (W : Edges), Disjoint T B → On T W →
        Geometry B L Z F (W ∪ J) p port ∧
        (W ∪ J).image (decode p port) = W ∪ F ∧
        ((W ∪ J : Edges) : Set Edge).InjOn (decode p port) := by
  classical
  let port (x : ℕ) := if h : (nbr F x (B \ Z)).Nonempty then h.choose else p
  have unique {x v : ℕ} (hx : x ∈ L) (hv : v ∈ B \ Z) (he : s(x,v) ∈ F) : port x = v := by
    have hm : v ∈ nbr F x (B \ Z) := Finset.mem_filter.mpr ⟨hv, he⟩
    have h : (nbr F x (B \ Z)).Nonempty := ⟨v, hm⟩
    exact (dif_pos h).trans (Finset.card_le_one_iff.mp (one x hx) h.choose_spec hm)
  let label (v : ℕ) := if v ∈ B \ Z then p else v
  let enc := Sym2.map label
  let J := F.image enc
  have outsideL {x} (hx : x ∈ L) : x ∉ B := Finset.disjoint_left.mp hd hx
  have fixed {x} (hx : x ∉ B) : label x = x := if_neg (fun h => hx (Finset.sdiff_subset h))
  have ne_proxy {x} (hx : x ∉ B) : x ≠ p := fun he => hx (he ▸ Finset.sdiff_subset hp)
  have lab {v} (hv : v ∈ B) : label v ∈ insert p Z := by
    by_cases hz : v ∈ Z <;> simp [label, hv, hz]
  have enc_cross {x v} (hx : x ∈ L) : enc s(x,v) = s(x,label v) := by
    simp only [enc, Sym2.map_mk, fixed (outsideL hx)]
  have repr {e : Edge} (he : e ∈ J) : ∃ x ∈ L, ∃ v ∈ B, s(x,v) ∈ F ∧ e = s(x,label v) := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x, hx, v, hv, h, rfl⟩ := orient hc hf
    exact ⟨x, hx, v, hv, h, enc_cross hx⟩
  have undoF {e : Edge} (he : e ∈ F) : decode p port (enc e) = e := by
    obtain ⟨x, hx, v, hv, hvx, rfl⟩ := orient hc he
    rw [enc_cross hx, decode_mk, if_neg (ne_proxy (outsideL hx))]
    by_cases hr : v ∈ B \ Z
    · simp only [label, if_pos hr, if_true, unique hx hr hvx]
    · have hne : v ≠ p := fun he => hr (he ▸ hp)
      simp only [label, if_neg hr, if_neg hne]
  refine ⟨port, J, ?_, Finset.card_image_le, ?_⟩
  · intro x y he
    obtain ⟨a, ha, v, hv, _, heq⟩ := repr he
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨ha, lab hv⟩
    · exact .inr ⟨ha, lab hv⟩
  intro T W hTB onW
  have away {e : Edge} (he : e ∈ W) {x : ℕ} (hx : x ∈ e) : x ∉ B := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.disjoint_left.mp hTB (onW he).1
      · exact Finset.disjoint_left.mp hTB (onW he).2.1
  have undoW {e : Edge} (he : e ∈ W) : enc e = e ∧ decode p port e = e := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hx := away he (Sym2.mem_mk_left ..)
      have hy := away he (Sym2.mem_mk_right ..)
      simp [enc, fixed hx, fixed hy, ne_proxy hx, ne_proxy hy]
  have pre {e : Edge} (he : e ∈ W ∪ J) : ∃ f ∈ W ∪ F, enc f = e := by
    rcases Finset.mem_union.mp he with hw | hj
    · exact ⟨e, Finset.mem_union_left _ hw, (undoW hw).1⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨f, Finset.mem_union_right _ hf, rfl⟩
  have undo {f : Edge} (hf : f ∈ W ∪ F) : decode p port (enc f) = f := by
    rcases Finset.mem_union.mp hf with hw | hF
    · rw [(undoW hw).1, (undoW hw).2]
    · exact undoF hF
  refine ⟨⟨hd, ?_, ?_⟩, ?_, ?_⟩
  · intro x he
    obtain hw | hj := Finset.mem_union.mp he
    · exact (away hw (Sym2.mem_mk_right ..) (Finset.sdiff_subset hp)).elim
    obtain ⟨a, ha, v, hv, hf, eq⟩ := repr hj
    rcases Sym2.eq_iff.mp eq with ⟨rfl, hl⟩ | ⟨_, hap⟩
    · have hr : v ∈ B \ Z := by
        by_contra hn
        have hvp : p = v := hl.trans (if_neg hn)
        exact hn (hvp ▸ hp)
      rw [unique ha hr hf]
      exact ⟨ha, hr, hf⟩
    · exact (ne_proxy (outsideL ha) hap.symm).elim
  · intro e he v hve hvB hvp
    rcases Finset.mem_union.mp he with hw | hj
    · exact (away hw hve hvB).elim
    obtain ⟨a, ha, u, hu, _, rfl⟩ := repr hj
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact (outsideL ha hvB).elim
    · exact (Finset.mem_insert.mp (lab hu)).resolve_left hvp
  · ext e
    constructor
    · rintro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨f, hf, rfl⟩ := pre hq
      rwa [undo hf]
    · intro he
      refine Finset.mem_image.mpr ⟨enc e, ?_, undo he⟩
      rcases Finset.mem_union.mp he with hw | hf
      · rw [(undoW hw).1]; exact Finset.mem_union_left _ hw
      · exact Finset.mem_union_right W (Finset.mem_image_of_mem enc hf)
  · intro q hq q' hq' he
    obtain ⟨f, hf, rfl⟩ := pre hq
    obtain ⟨f', hf', rfl⟩ := pre hq'
    exact congrArg enc ((undo hf).symm.trans (he.trans (undo hf')))

end EG.Proxy
