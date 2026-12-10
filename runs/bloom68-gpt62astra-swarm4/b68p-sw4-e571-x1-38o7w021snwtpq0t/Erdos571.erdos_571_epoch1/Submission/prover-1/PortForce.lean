import Submission.WeakPort
import Submission.PortRows
import Submission.PortScaffold

/-! # Forcing an oriented power by multivariate port gluing -/
namespace Erdos571.Port.Join
open Finset SimpleGraph Function
universe u v
variable {X : Type u} {T : SimpleGraph X} {s : X → Bool} {B K : Part X} {a : ℕ}
variable (D : Join T s B K a)

private def anchorLabel (i : Fin a) : (D.arm i).verts := ⟨D.anchor i,D.anchor_mem i⟩

/-- An abundant kernel, together with ordinary forcing for each arm in all dense edge
restrictions, forces the original oriented power. Threshold dependencies are packaged here:
the abundance denominator `Q` is chosen *before* the port block size and the ampleness cutoff. -/
theorem force (hK : (Shape K T).Connected) (hfixed : (Shape D.scaffold T).Connected)
    (hni : ∀ i x, x ∈ (D.arm i).verts → ∃ y ∈ (D.arm i).verts, T.Adj x y)
    (Q t : ℕ) (hQ : 0 < Q) : ∃ M U A₀ d₀ : ℕ, 0<M ∧ 0<U ∧
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (c : V → Bool) (d A : ℕ), (∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) →
        (∀ v, G.degree v ≤ d) → d₀ ≤ d → A₀ ≤ A →
        (open Classical in ∀ i (H : SimpleGraph V), H ≤ G → Fintype.card V * d ≤ U * #H.edgeFinset →
          Nonempty (Bundle T (D.arm i) H s c M)) →
        (open Classical in Fintype.card V * d ^ (K.verts.card-1) ≤ Q * #{f : Placement T K G s c | Ample A f}) →
        Nonempty (Bundle T B G s c t) := by
  classical
  let P := 2*Q
  let L := PortRows.densityLoss a t P
  let M := PortRows.leafCount a t P
  let Z := 2*Q*(a+1)
  let h := M*B.verts.card
  let Fmax := K.verts.card + a*h
  have hhM : ∀ a t P, 0<P → 0<PortRows.leafCount a t P := by
    intro a t P hP
    cases a with
    | zero => exact Nat.zero_lt_one
    | succ a => exact lt_of_lt_of_le (by dsimp [PortRows.stepLeaves]; positivity) (le_max_left ..)
  have hL : 0<L := by
    cases a with
    | zero => exact Nat.zero_lt_one
    | succ a => exact lt_of_lt_of_le (show 0<2*P by dsimp [P]; positivity) (le_max_left ..)
  have hP : 0<P := by dsimp [P]; positivity
  have hM := hhM a t P hP
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hU : 0<weakPortQ L Z Fmax := by unfold weakPortQ; positivity
  refine ⟨M,weakPortQ L Z Fmax,D.glueBudget t M+1,weakPortD₀ L Fmax,hM,hU,?_⟩
  intro V _ _ G _ c d A hc hd hlarge hA hbranches habund
  let b (i : Fin a) := D.anchorLabel i
  let y (i : Fin a) := D.armPort i
  have hb (i : Fin a) : (b i).val ∈ (D.arm i).roots := D.anchor_root i
  have hy (i : Fin a) : (y i).val ∉ (D.arm i).roots :=
    fun hy ↦ D.port_free i ((D.a_root _ _ (y i).prop).mp hy)
  choose S hS hgood using fun i : Fin a ↦
    weak_port T (D.arm i) G s c (b i) (y i) (hb i) (hy i) (D.anchor_edge i) (hni i) hc hM hL hZ hlarge (hbranches i)
  have hdpos : 0<d := (show 0<weakPortD₀ L Fmax by unfold weakPortD₀; omega).trans_le hlarge
  obtain ⟨f₀,R,havoid,hdens,hreal⟩ := D.scaffold_rows hK hfixed hdpos hd hQ S hS habund
  let v (i : Fin a) : V := f₀.val (D.coreStem i)
  let N (i : Fin a) := G.neighborFinset (v i)
  let F₀ : Finset V := univ.map f₀.val.toEmbedding
  have hF₀ (x : K.verts) : f₀.val x ∈ F₀ := mem_map.mpr ⟨x,mem_univ x,rfl⟩
  have hcol (i : Fin a) : c (v i) = s (b i) := (f₀.prop _).trans (D.anchor_shore i).symm
  let good (i : Fin a) (W Y : Finset V) := Block T (D.arm i) G s c (b i) (y i) (v i) M W Y
  have hn (i : Fin a) : (N i).card ≤ d := by simpa only [N,card_neighborFinset_eq_degree] using hd (v i)
  have htups (r : Fin a → V) (hr : r∈R) (i : Fin a) : r i ∈ N i := by
    obtain ⟨g,_,he,hr'⟩ := hreal r hr
    exact (G.mem_neighborFinset _ _).mpr (D.row_adj he hr' i)
  obtain ⟨W,Y,C,hw,hwsep,hgrid⟩ := PortRows.exists_grid (k := a) (t := t) (Q := P) (h := h) N R good F₀
    hdpos hP hn htups hdens (by
      intro i U hUN hdU F hF
      have hf' : F.card ≤ Fmax := by simpa [F₀,Fmax] using hF
      obtain ⟨W,Y,hb,hdis,hcard,hy₁,hy₂,hy₃⟩ := hgood i (v i) (havoid i) (hcol i) U (by convert! hUN using 1; congr 1; apply Subsingleton.elim) hdU F hf'
      have hcard' : W.card ≤ h := hcard.trans (Nat.mul_le_mul_left M (card_le_card (D.a_sub i)))
      exact ⟨W,Y,hb,hdis,hcard',hy₁,hy₂,hy₃⟩)
  choose branch hanch hoff hleaf using fun i ↦ (hw i).1
  let elt (i : Fin a) : Fin t ↪ V := (Fintype.equivFinOfCardEq (α := C i) (by simpa using (hw i).2.2.2.2.2.2.2)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hel (i : Fin a) (j : Fin t) : elt i j ∈ C i := Subtype.prop _
  have helY (i : Fin a) (j : Fin t) : elt i j ∈ Y i := (hw i).2.2.2.2.2.2.1 (hel i j)
  choose idx hidx using fun (i : Fin a) (j : Fin t) ↦ (hleaf i (elt i j)).mp (helY i j)
  let key (i : Fin a) : Fin t ↪ Fin M := ⟨idx i,fun {j j'} e ↦ (elt i).injective
    (((hidx i j).symm.trans (congrArg (fun m ↦ ((branch i).lay m).val (y i)) e)).trans (hidx i j'))⟩
  choose row hamp hes hports using fun j : Fin t ↦ hreal (fun i ↦ elt i j) (hgrid _ (fun i ↦ hel i j))
  have hW (i m x) (hx : x ≠ b i) : ((branch i).lay m).val x ∈ W i := (hoff i _).mpr ⟨m,x,hx,rfl⟩
  have hdis (i : Fin a) : Disjoint (W i) F₀ := (hw i).2.1
  have hsep (i i' : Fin a) (hi : i≠i') (m n x x') :
      ((branch i).lay m).val x ≠ ((branch i').lay n).val x' := by
    by_cases hx : x=b i <;> by_cases hx' : x'=b i'
    · rw [hx,hx',hanch,hanch]
      exact fun e ↦ hi (D.stem.injective (congrArg (fun x : K.verts ↦ x.val) (f₀.val.injective e)))
    · rw [hx,hanch]
      exact fun he ↦ disjoint_left.mp (hdis i') (hW i' n x' hx') (he ▸ hF₀ _)
    · rw [hx',hanch]
      exact fun he ↦ disjoint_left.mp (hdis i) (hW i m x hx) (he.symm ▸ hF₀ _)
    · exact fun he ↦ disjoint_left.mp (hwsep hi) (hW i m x hx) (he.symm ▸ hW i' n x' hx')
  have hop (x : K.verts) (hx : x.val ∈ B.roots) : x.val ∉ Set.range D.port := by
    rintro ⟨i,hi⟩; exact D.port_free i (hi ▸ hx)
  have hstore (i m x) (z : K.verts) (hz : z.val ∈ B.roots) : ((branch i).lay m).val x ≠ f₀.val z := by
    by_cases hx : x = b i
    · rw [hx,hanch]; intro he
      obtain rfl : z=D.coreStem i := (f₀.val.injective he).symm
      exact D.stem_unpinned i ((D.k_root _ (D.stem_mem i)).mpr (.inl hz))
    · exact fun he ↦ disjoint_left.mp (hdis i) (hW i m x hx) (he.symm ▸ hF₀ z)
  obtain ⟨res,_,_⟩ := D.glue f₀ branch key row hsep hstore (fun j z hz ↦ hes j z (hop z hz))
    (fun j i ↦ (hports j i).trans (hidx i j).symm) hamp hA
  exact ⟨res⟩

end Erdos571.Port.Join
