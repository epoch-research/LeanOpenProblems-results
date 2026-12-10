import Submission.Proof.VerticalCutGraph
import Submission.Proof.VerticalCutCatalog

/-! Physical and auxiliary coordinates are different data. A label is
compared as a rational FUNCTION, not as a pair of polynomial expressions. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack FiberSweep
open scoped Classical

def name (f : G) := RatFunc.mk f.num f.den

def pinsAt (T : Table) (i : Fin 3) := T.sites.image (fun h ↦ T.w h i)

structure Chart (T : Table) (D : ℕ) where
  graph : Fin 2 → ℂ → G
  vertical : ℂ → ℂ
  y : ℂ → ℂ
  degree : ∀ j p, bounded (graph j p) D
  definedAt : ∀ h ∈ T.sites, ∀ j : Fin 2, (graph j (T.w h j.castSucc)).den.eval (vertical (T.w h 2))≠0
  read : ∀ h ∈ T.sites, ∀ j : Fin 2, (graph j (T.w h j.castSucc)).val (vertical (T.w h 2)) = y h
  inj : Set.InjOn (fun h ↦ (vertical (T.w h 2),y h)) T.sites

variable {T : Table} {D : ℕ}
abbrev Chart.x (C : Chart T D) (h : ℂ) := C.vertical (T.w h 2)
abbrev Chart.atG (C : Chart T D) (j : Fin 2) (h : ℂ) := C.graph j (T.w h j.castSucc)
def Chart.regular (C : Chart T D) := (∀ j, Set.InjOn (name ∘ C.graph j) (pinsAt T j.castSucc)) ∧ Set.InjOn C.vertical (pinsAt T 2) ∧
  ∀ h ∈ T.sites, (C.atG 0 h).Distinct (C.atG 1 h)

def Chart.restrict (C : Chart T D) {S : Finset ℂ} (hs : S ⊆ T.sites) : Chart (T.restrict S hs) D where
  graph := C.graph
  vertical := C.vertical
  y := C.y
  degree := C.degree
  definedAt h hh := C.definedAt h (hs hh)
  read h hh := C.read h (hs hh)
  inj := C.inj.mono hs

theorem pin_bound (T : Table) (i : Fin 3) : (pinsAt T i).card ≤ T.pins.card :=
  card_le_card (image_subset_iff.mpr fun h hh ↦ T.pin_mem h hh i)

/-- A single graph has one finite ordinate at each vertical, even when
its representations or the ordinary nominations differ. -/
theorem Chart.graph_inj (C : Chart T D) (j : Fin 2) {u v : ℂ} (hu : u∈T.sites) (hv : v∈T.sites)
    (eq : name (C.atG j u)=name (C.atG j v)) (ex : C.x u=C.x v) : u=v := by
  let f := C.atG j u; let g := C.atG j v
  have nf := C.definedAt u hu j; have ng := C.definedAt v hv j
  have cross := (RatFunc.mk_eq_mk (show f.den≠0 from fun z ↦ nf (by change f.den.eval _=0; simp [z]))
    (show g.den≠0 from fun z ↦ ng (by change g.den.eval _=0; simp [z]))).mp eq
  apply C.inj hu hv (Prod.ext ex ?_); change C.y u=C.y v; rw [←C.read u hu j,←C.read v hv j]
  change f.den.eval (C.x u)≠0 at nf; change f.num.eval (C.x u)/f.den.eval (C.x u)=g.num.eval (C.x v)/g.den.eval (C.x v); rw [ex] at nf ⊢
  apply (div_eq_div_iff nf ng).mpr; exact (by simpa using congrArg (Polynomial.eval (C.x v)) cross)

theorem Chart.x_cap (C : Chart T D) (S : Finset ℂ) (hs : S ⊆ T.sites) (x : ℂ) (same : ∀ z∈S,C.x z=x) : S.card≤T.pins.card := by
  apply card_le_card_of_injOn (fun z ↦ T.w z 0) (fun z hz ↦ T.pin_mem z (hs hz) 0)
  intro u hu v hv eq; exact C.graph_inj 0 (hs hu) (hs hv) (congrArg (name ∘ C.graph 0) eq) ((same _ hu).trans (same _ hv).symm)

theorem Chart.name_cap (C : Chart T D) (j : Fin 2) (S : Finset ℂ) (hs : S⊆T.sites) (g : RatFunc ℂ)
    (same : ∀ z∈S,name (C.atG j z)=g) : S.card ≤ T.pins.card := by
  exact card_le_card_of_injOn (fun z ↦ T.w z 2) (fun z hz ↦ T.pin_mem z (hs hz) 2) (fun u hu v hv eq ↦
    C.graph_inj j (hs hu) (hs hv) ((same _ hu).trans (same _ hv).symm) (congrArg C.vertical eq))

/-- Deterministic heavy-fiber removal plus one rank per light fiber. Loss
is explicit; no assumption on how density changes in a physical decoder. -/
theorem thin_one {P M A : Type*} [DecidableEq P] [DecidableEq M] [DecidableEq A] (pins : Finset P) (marks : Finset M)
    (pin : M → P) (key : P → A) (used : ∀ z∈marks,pin z∈pins) {n K : ℕ} (hp : pins.card≤n) (kp : 0<K)
    (cap : ∀ a, (marks.filter (fun z ↦ key (pin z)=a)).card ≤ n) :
    ∃ S ⊆ marks, Set.InjOn key (S.image pin) ∧ K*marks.card ≤ n^2+K^2*S.card := by
  let fiber (u : A) := pins.filter (fun p ↦ key p=u)
  let bad := (pins.image key).filter (fun u ↦ K < (fiber u).card)
  have hb : bad.card*K ≤ n := calc
    _ ≤ ∑ u ∈ bad,(fiber u).card := card_nsmul_le_sum _ _ _ (fun u hu ↦ (mem_filter.mp hu).2.le)
    _ ≤ ∑ u ∈ pins.image key,(fiber u).card := sum_le_sum_of_subset (filter_subset ..)
    _ = pins.card := (card_eq_sum_card_fiberwise (fun p h ↦ mem_image_of_mem key h)).symm
    _ ≤ _ := hp
  let poor := marks.filter (fun z ↦ key (pin z)∈bad)
  have pay : poor.card ≤ bad.card*n := calc
    _ = ∑ u ∈ bad,(poor.filter (fun z ↦ key (pin z)=u)).card := card_eq_sum_card_fiberwise (fun _ h ↦ (mem_filter.mp h).2)
    _ ≤ _ := sum_le_card_nsmul _ _ _ (fun u _ ↦ (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (cap u))
  let rest := marks \ poor
  have small (z : rest) : (fiber (key (pin z.val))).card ≤ K := by
    by_contra! big; obtain ⟨hm,hn⟩ := mem_sdiff.mp z.property; exact hn (mem_filter.mpr ⟨hm,mem_filter.mpr ⟨mem_image_of_mem _ (used _ hm),big⟩⟩)
  let r (z : rest) : Fin K := ⟨((fiber (key (pin z.val))).equivFin ⟨pin z.val,mem_filter.mpr ⟨used _ (mem_sdiff.mp z.property).1,rfl⟩⟩).val,
    Nat.lt_of_lt_of_le (Fin.isLt _) (small z)⟩
  have R (z w : rest) (e : r z=r w) (h : key (pin z.val)=key (pin w.val)) : pin z.val=pin w.val := by
    have vals := congrArg Fin.val e; dsimp only [r] at vals
    have aux {u v : A} (e : u=v) (p : fiber u) (q : fiber v) (h : ((fiber u).equivFin p).val=((fiber v).equivFin q).val) : p.val=q.val := by
      subst v; exact congrArg Subtype.val ((fiber u).equivFin.injective (Fin.ext h))
    exact aux h _ _ vals
  let grp (j : Fin K) := univ.filter (fun z : rest ↦ r z=j)
  obtain ⟨j,_,maxi⟩ := univ.exists_max_image (fun j ↦ (grp j).card) ⟨⟨0,kp⟩,mem_univ _⟩
  let S := (grp j).image Subtype.val
  have sub : S⊆marks := by intro z h; obtain ⟨p,_,rfl⟩ := mem_image.mp h; exact (mem_sdiff.mp p.property).1
  have cnt : rest.card ≤ K*S.card := by
    have b := card_eq_sum_card_fiberwise (s := (univ : Finset rest)) (t := univ) (f := r) (fun z _ ↦ mem_univ _)
    rw [card_univ,Fintype.card_coe] at b; rw [b]; apply (sum_le_card_nsmul _ _ _ (fun i _ ↦ maxi i (mem_univ i))).trans_eq
    simp only [card_univ,Fintype.card_fin,S,card_image_of_injective _ Subtype.val_injective,smul_eq_mul]
  refine ⟨S,sub,?_,?_⟩
  · intro u hu v hv e
    obtain ⟨x,hx,ex⟩ := mem_image.mp hu; obtain ⟨y,hy,ey⟩ := mem_image.mp hv
    obtain ⟨p,mp,ep⟩ := mem_image.mp hx; obtain ⟨q,mq,eq⟩ := mem_image.mp hy
    have h₁ : r p=j := (mem_filter.mp mp).2; have h₂ : r q=j := (mem_filter.mp mq).2
    rw [←ex,←ey,←ep,←eq] at e ⊢; exact R p q (h₁.trans h₂.symm) e
  · have mass : rest.card+poor.card=marks.card := card_sdiff_add_card_eq_card (filter_subset ..)
    nlinarith only [Nat.mul_le_mul_left K cnt,Nat.mul_le_mul_left K pay,Nat.mul_le_mul_right n hb,congrArg (K*·) mass]

end
end Research104.VerticalCut
