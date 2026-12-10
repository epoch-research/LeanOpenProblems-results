import Submission.Chain.LongGuide

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Every prefix is forced on every refinement. The base is a star at a
short root of the prescribed color; no minimum-degree assumption is needed. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

private theorem pin_large {H : Host} (col : Bool) {n b : ℕ} (hv : H.verts.card≤n)
    (hm : n*b < H.edges.card) : ∃ p∈H.verts, H.side p=col ∧ b≤(H.nb p).card := by
  by_contra! hn
  let get (u : Bool) (e : ℕ×ℕ) := if u then e.2 else e.1
  have spec (e) (he : e∈H.edges) : get col e ∈ H.verts ∧ H.side (get col e) = col ∧ get (!col) e ∈ H.nb (get col e) := by
    obtain ⟨ha,hb,hx,hy⟩ := H.valid e he; cases col
    · exact ⟨ha,hx,mem_filter.mpr ⟨hb,Or.inl he⟩⟩
    · exact ⟨hb,hy,mem_filter.mpr ⟨ha,Or.inr he⟩⟩
  have h := fiber_upper H.edges (get col) H.verts (fun e he ↦ (spec e he).1) (m:=b) (by
    intro p hp; by_cases h : H.side p=col
    · apply le_trans _ (hn p hp h).le; apply card_le_card_of_injOn (get (!col))
      · intro e he; obtain ⟨he,eq⟩ := mem_filter.mp he; exact eq ▸ (spec _ he).2.2
      · intro e he f hf eq; have t := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
        cases col
        · exact Prod.ext t eq
        · exact Prod.ext eq t
    · have e : (H.edges.filter fun e ↦ get col e=p)=∅ := by
        apply filter_eq_empty_iff.mpr; intro e he eq; exact h (eq ▸ (spec _ he).2.1)
      simp [e])
  exact hm.not_ge (h.trans (Nat.mul_le_mul_right b hv))

private theorem star_at {H : Host} {P : Form} {x p o b} (hn : x≠p) (hx : x∉P.roots) (hp : p∈P.roots)
    (hs : P.side p = !P.side x) {z} (hz : z∈H.verts) (col : H.side z=xor (P.side p) o)
    (hdeg : b≤(H.nb z).card) : ∃ f, Placed P (single x p) H o (b:=b) f := by
  let g := ((Fin.castLEEmb hdeg).trans (H.nb z).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have hg (r) : g r ∈ H.nb z := ((H.nb z).equivFin.symm (Fin.castLEEmb hdeg r)).property
  have near (r) := (mem_filter.mp (hg r)).2
  have fresh (r) : g r ≠ z := (adj_ne (near r)).symm
  have color (r) : H.side (g r)=xor (P.side x) o := by
    rw [(adj_info (near r)).2.2,col,hs]; cases P.side x <;> cases o <;> rfl
  let f (r : Fin b) (t : ℕ) := if t=p then z else g r
  have fx (r) : f r x=g r := if_neg hn
  have fp (r) : f r p=z := if_pos rfl
  refine ⟨f,⟨?_,?_,?_,?_⟩⟩
  · intro r t ht; rcases mem_insert.mp ht with rfl|ht
    · exact fx r ▸ And.intro (mem_filter.mp (hg r)).1 (color r)
    · obtain rfl := mem_singleton.mp ht; exact fp r ▸ And.intro hz col
  · intro r e he; obtain rfl := mem_singleton.mp he; simpa only [fx,fp] using adj_swap (near r)
  · intro i j a ha b hb eq
    have ha' : a=x ∨ a=p := by simpa [single] using ha
    have hb' : b=x ∨ b=p := by simpa [single] using hb
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
    · exact ⟨rfl,Or.inl (g.injective (by simpa only [fx] using eq))⟩
    · exact (fresh i (by simpa only [fx,fp] using eq)).elim
    · exact (fresh j (by simpa only [fx,fp] using eq.symm)).elim
    · exact ⟨rfl,Or.inr hp⟩
  · intro i j a ha hr; rcases (show a=x ∨ a=p by simpa [single] using ha) with rfl|rfl
    · exact (hx hr).elim
    · rw [fp,fp]

def StageForce (W : World) (G : Seq) (P : Form) (o : Bool) (B : Stage) :=
  ∀ H, W.Ref H G → ∀ b, ∀ᶠ i in W.u.toFilter, ∃ f, Placed P B (H i) o (b:=b) f

theorem star_force {W : World} {G : Seq} {P : Form} {x p o} (hb : W.Bounded G)
    (hn : x≠p) (hx : x∉P.roots) (hp : p∈P.roots) (hs : P.side p = !P.side x) :
    StageForce W G P o (single x p) := by
  intro H href b; obtain ⟨C,hC⟩ := href.1
  filter_upwards [hC,bounded_sub hb href,W.npos,W.d_top.eventually_ge_atTop (C*b+1)] with i hC hb hnpos hd
  obtain ⟨z,hz,hs',hg⟩ := pin_large (H:=H i) (xor (P.side p) o) (b:=b) hb.1 (by
    by_contra! bad; have h' := hC.trans (Nat.mul_le_mul_left C bad)
    have := Nat.mul_lt_mul_of_pos_left (show C*b<W.d i by omega) hnpos
    exact this.not_ge (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h'))
  exact star_at hn hx hp hs hz hs' hg

/-- Extract on `H` with the *final* budget, invoke the preceding prefix on
`J`, and lift to `H`. No assumption on the abundance of individual old pins. -/
theorem advance {W : World} {G j k op P B q L p} (hj : 3≤j) (hk : j≤k) (hb : W.Bounded G)
    (hs : AllSmall W G (j-1)) (hp : Persistent W G (pathForm j) op)
    (old : StageForce W G P op B) (att : Attach P B q L p) (closed : ∀ e∈B.E, e.1∈B.V ∧ e.2∈B.V)
    (idx : ℕ) (color : P.side (q 0) = chainSide k (site idx)) (len : k≤L) :
    StageForce W G P op (B.join (segment q L)) := by
  intro H href b
  obtain ⟨R,J,hJ,hm⟩ := menu_refinement hj hk hb hs hp H href idx L b B.V.card (budget b B.V.card L) len
  filter_upwards [hm,old J (ref_trans hJ href) R,hJ.2] with i menu prec sub
  obtain ⟨f,hf⟩ := prec; exact lift_guide att closed sub (color ▸ menu) hf

end
end SC.Long
