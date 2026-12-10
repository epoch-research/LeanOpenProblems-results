import Submission.Light.PLCensusShape

/-! # Injectively extending canonical partial vertex maps in a thick vertex set -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance censusGrowFinDecEq {n : ℕ} : DecidableEq (Fin n) := fun _ _ => propDecidable _
variable {T : Page} {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V} {col : V→Bool} {b : Bool}

private def Typed (D : Finset Pos) (f : D→V) (T : Page) (U : Finset V) (G : SimpleGraph V) (col : V→Bool) (b : Bool) :=
    Function.Injective f ∧ (∀ y, f y∈U) ∧ (∀ h : .hub T.lo∈D, col (f ⟨.hub T.lo,h⟩)=b) ∧
    ∀ y : D, y.val≠.hub T.lo → ∀ h : parent T y∈D, G.Adj (f ⟨parent T y,h⟩) (f y)

private abbrev Partial (D : Finset Pos) (T : Page) (U : Finset V) (G : SimpleGraph V) (col : V→Bool) (b : Bool) :=
  {f : D→V // Typed D f T U G col b}

private abbrev Closed (T : Page) (D : Finset Pos) := ∀ y∈D, y≠.hub T.lo → parent T y∈D

private theorem add_pos {D : Finset Pos} (root : .hub T.lo∈D) (closed : Closed T D) {y : Pos} (hy : y∉D) (py : parent T y∈D)
    {q : ℕ} (hsize : D.card≤q) (deg : ∀ v∈U, 2*q ≤ (G.neighborFinset v ∩ U).card) :
    Fintype.card (Partial D T U G col b)*q ≤ Fintype.card (Partial (insert y D) T U G col b) := by
  let M := Partial D T U G col b
  let R := Partial (insert y D) T U G col b
  let safe (f : M) := (G.neighborFinset (f.val ⟨_,py⟩) ∩ U) \ (univ.image f.val)
  have cap (f : M) : q ≤ (safe f).card := by
    have h₁ := deg _ (f.prop.2.1 ⟨_,py⟩)
    have h₂ := card_le_card_sdiff_add_card (s := G.neighborFinset (f.val ⟨_,py⟩) ∩ U) (t := univ.image f.val)
    have h₃ : (univ.image f.val).card ≤ D.card := by simpa using card_image_le (f := f.val) (s := univ)
    change _ ≤ (safe f).card+_ at h₂; omega
  let sel (f : M) : Fin q ↪ safe f := (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using cap f)).some
  have extend (f : M) (i : Fin q) : ∃ g : R, (∀ x : D, g.val ⟨x,mem_insert_of_mem x.prop⟩=f.val x) ∧ g.val ⟨y,mem_insert_self ..⟩=(sel f i).val := by
    let v := (sel f i).val
    obtain ⟨hN,hn⟩ := mem_sdiff.mp (sel f i).prop; obtain ⟨hAdj,hU⟩ := mem_inter.mp hN
    let g (x : ↥(insert y D)) := if h : x.val∈D then f.val ⟨_,h⟩ else v
    have old x (h : x.val∈D) : g x=f.val ⟨_,h⟩ := dif_pos h
    have newV x (h : x.val∉D) : g x=v := dif_neg h
    have newP (x : ↥(insert y D)) (h : x.val∉D) : x.val=y := (mem_insert.mp x.prop).resolve_right h
    have fresh (x : D) : f.val x ≠ v := by
      intro e; change v ∉ _ at hn; rw [← e] at hn; exact hn (mem_image_of_mem f.val (mem_univ x))
    refine ⟨⟨g,?_,?_,?_,?_⟩,fun x => old _ x.prop,newV _ hy⟩
    · intro x z e; apply Subtype.ext
      by_cases hx : x.val∈D <;> by_cases hz : z.val∈D
      · rw [old _ hx,old _ hz] at e; exact congrArg (fun x : D => x.val) (f.prop.1 e)
      · rw [old _ hx,newV _ hz] at e; exact (fresh _ e).elim
      · rw [newV _ hx,old _ hz] at e; exact (fresh _ e.symm).elim
      · exact (newP x hx).trans (newP z hz).symm
    · intro x; by_cases h : x.val∈D
      · rw [old _ h]; exact f.prop.2.1 _
      · rw [newV _ h]; exact hU
    · intro h; rw [old _ root]; exact f.prop.2.2.1 _
    · intro x h hp; by_cases hh : x.val∈D
      · have hpD := closed x hh h; rw [old _ hpD,old _ hh]; exact f.prop.2.2.2 ⟨_,hh⟩ h hpD
      · have e := newP x hh; have hpD : parent T x.val∈D := by rw [e]; exact py
        rw [newV _ hh,old _ hpD]; have H := (G.mem_neighborFinset ..).mp hAdj
        exact (congrArg f.val (Subtype.ext (congrArg (parent T) e) : (⟨_,hpD⟩:D)=⟨_,py⟩)) ▸ H
  let g (z : M×Fin q) := (extend z.1 z.2).choose
  have inj : Function.Injective g := by
    rintro ⟨f,i⟩ ⟨f',j⟩ eq
    have he : f=f' := by
      apply Subtype.ext; funext x
      have := congrArg (fun r : R => r.val ⟨x.val,mem_insert_of_mem x.prop⟩) eq
      exact (extend f i).choose_spec.1 x |>.symm.trans (this.trans ((extend f' j).choose_spec.1 x))
    subst f'
    have h := congrArg (fun r : R => r.val ⟨y,mem_insert_self ..⟩) eq
    have h' := (extend f i).choose_spec.2.symm.trans (h.trans (extend f j).choose_spec.2)
    exact Prod.ext rfl ((sel f).injective (Subtype.ext h'))
  simpa [M,R,Fintype.card_prod] using Fintype.card_le_of_injective g inj

/-- Full retained rows, anchored at a first hub of prescribed colour. -/
theorem greedy_grow {h : T.lo<T.hi} (hk : 2≤T.k) {K : ℕ} (w : Host K) (U : Finset (Fin w.n)) {q : ℕ}
    (hcard : T.vertices.card≤q) (deg : ∀ v∈U, 2*q ≤ (w.G.neighborFinset v ∩ U).card) :
    (U.filter (fun v => w.col v=w.b)).card*q^T.e ≤ (pages T h w).card := by
  let M D := Partial D T U w.G w.col w.b
  have grow (D : Finset Pos) (root : .hub T.lo∈D) (hD : D⊆T.vertices) (closed : Closed T D) :
      Fintype.card (M D)*q^(T.vertices.card-D.card) ≤ Fintype.card (M T.vertices) := by
    induction eq : T.vertices.card-D.card using Nat.strong_induction_on generalizing D with
    | h n ih =>
      by_cases he : D=T.vertices
      · subst D; simp at eq; simp [← eq]
      have hn : (T.vertices\D).Nonempty := sdiff_nonempty.mpr (fun H => he (Subset.antisymm hD H))
      obtain ⟨x,hx,hmin⟩ := exists_min_image _ (depth T) hn
      obtain ⟨hxV,hxD⟩ := mem_sdiff.mp hx
      obtain ⟨hp,hlt⟩ := parent_earlier hk hxV (fun e => hxD (e ▸ root))
      have hpar : parent T x∈D := by by_contra hh; exact (not_lt_of_ge (hmin _ (mem_sdiff.mpr ⟨hp,hh⟩))) hlt
      have step := add_pos (col := w.col) (b := w.b) root closed hxD hpar ((card_le_card hD).trans hcard) deg
      have card := card_insert_of_notMem hxD
      have npos := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD,he⟩)
      have hrec := ih (n-1) (by omega) (insert x D) (mem_insert_of_mem root) (insert_subset hxV hD)
        (by intro y hy h; rcases mem_insert.mp hy with rfl|hh
            · exact mem_insert_of_mem hpar
            · exact mem_insert_of_mem (closed y hh h)) (by omega)
      calc _ = (Fintype.card (M D)*q)*q^(n-1) := by
                rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
           _ ≤ _ := (Nat.mul_le_mul_right _ step).trans hrec
  let R : Finset Pos := {.hub T.lo}
  have root : .hub T.lo∈R := mem_singleton_self _
  have hV : .hub T.lo∈T.vertices := (has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,h⟩)
  have hg := grow R root (singleton_subset_iff.mpr hV) (by intro x hx hn; exact (hn (mem_singleton.mp hx)).elim)
  let L := U.filter fun v => w.col v=w.b
  let g (v : L) : M R := ⟨fun _ => v.val,(fun x y _ => Subtype.ext ((mem_singleton.mp x.prop).trans (mem_singleton.mp y.prop).symm)),
    (fun _ => (mem_filter.mp v.prop).1),(fun _ => (mem_filter.mp v.prop).2),fun x hn => (hn (mem_singleton.mp x.prop)).elim⟩
  have hseed : L.card ≤ Fintype.card (M R) := by
    rw [← Fintype.card_coe L]; apply Fintype.card_le_of_injective g; intro x y eq
    exact Subtype.ext (congrArg (fun f : M R => f.val ⟨.hub T.lo,root⟩) eq)
  have finish (f : M T.vertices) : f.val∈pages T h w := by
    apply mem_pages.mpr
    have ev x (hx : x∈T.vertices) : read h f.val x=f.val ⟨x,hx⟩ := dif_pos hx
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy e; rw [ev _ hx,ev _ hy] at e; exact congrArg Subtype.val (f.prop.1 e)
    · intro e he; obtain ⟨h1,h2⟩ := edge_ends he; obtain ⟨hp,hn⟩ := edge_parent hk he
      rw [ev _ h1,ev _ h2]; have H := f.prop.2.2.2 ⟨e.2,h2⟩ hn (hp ▸ h1); simpa only [hp] using H
    · rw [ev _ hV]; exact f.prop.2.2.1 hV
  have H : Fintype.card (M T.vertices) ≤ (pages T h w).card := by
    rw [← Fintype.card_coe (pages T h w)]; exact Fintype.card_le_of_injective (fun f : M T.vertices => (⟨f.val,finish f⟩ : pages T h w)) (fun _ _ eq => Subtype.ext (congrArg (fun r : pages T h w => r.val) eq))
  have exp : T.vertices.card-R.card=T.e := by simp [R,size_page h (by omega : 0<T.k)]
  rw [exp] at hg; exact (Nat.mul_le_mul_right _ hseed).trans (hg.trans H)

end
end PP.PL
