import Submission.RobustCatalog13
import Submission.DesignBound13
import Submission.KernelRedraw13


set_option linter.unusedSectionVars false
namespace Erdos101.FourLift
open Set Finset RobustCatalog
abbrev Perm := Equiv.Perm (Fin 4)


structure Web (F κ ρ : Type*) where
  x : ρ → Fin 4 → κ
  distinct : ∀ e, Function.Injective (x e)
  linear : ∀ {e f : ρ} {j h : κ}, j ≠ h → j ∈ range (x e) → h ∈ range (x e) →
    j ∈ range (x f) → h ∈ range (x f) → e=f
  a : ρ → Perm → F
  b : ρ → Perm → F

namespace Web
variable {F κ ρ : Type*} [Field F] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  (W : Web F κ ρ)

def ends (e:ρ) : Finset κ := Finset.univ.image (W.x e)

@[simp] theorem mem_ends {e:ρ} {j:κ} : j ∈ W.ends e ↔ j∈range (W.x e) := by simp [ends]

theorem x_mem (e:ρ) (i:Fin 4) : W.x e i ∈ W.ends e := W.mem_ends.mpr (mem_range_self i)

theorem width (e:ρ) : (W.ends e).card ≤ 4 := Finset.card_image_le.trans_eq (by simp)

abbrev star (E : Finset ρ) (j:κ) := Trim.star W.ends E j

private theorem same {e f:ρ} {j h:κ} (hjh : j≠h) (h₁:j∈W.ends e) (h₂:h∈W.ends e)
    (h₃:j∈W.ends f) (h₄:h∈W.ends f) : e=f :=
  W.linear hjh (W.mem_ends.mp h₁) (W.mem_ends.mp h₂) (W.mem_ends.mp h₃) (W.mem_ends.mp h₄)

theorem codegree (E : Finset ρ) {x y : κ} (hxy:x≠y) : (W.star (W.star E x) y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  exact W.same hxy (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 (Finset.mem_filter.mp he).2
    (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 (Finset.mem_filter.mp hf).2

theorem maxdegree (E : Finset ρ) (j:κ) : (W.star E j).card ≤ Fintype.card κ := by
  let partner (e:ρ) := if W.x e 0 = j then W.x e 1 else W.x e 0
  have hne (e:ρ) : j ≠ partner e := by
    dsimp [partner]; split_ifs with h
    · exact h ▸ fun hz => (show (0:Fin 4) ≠ 1 by decide) (W.distinct e hz)
    · exact Ne.symm h
  have hp (e:ρ) : partner e ∈ W.ends e := by dsimp [partner]; split_ifs <;> apply x_mem
  apply le_trans _ (Finset.card_univ : (Finset.univ : Finset κ).card = _).le
  apply Finset.card_le_card_of_injOn partner (fun _ _ => Finset.mem_univ _)
  intro e he f hf h
  exact W.same (hne e) (Finset.mem_filter.mp he).2 (hp e) (Finset.mem_filter.mp hf).2 (h ▸ hp f)

structure Core (k:ℕ) where
  V : Finset κ
  E : Finset ρ
  endpoints : ∀ e ∈ E, W.ends e ⊆ V
  degree : ∀ j ∈ V, k ≤ (W.star E j).card

namespace Core
variable {W} {k:ℕ} (C : W.Core k)

abbrev Rows := C.E × Perm

def slot (i:C.Rows) (j:Fin 4) : C.V := ⟨W.x i.1 (i.2 j), C.endpoints _ i.1.2 (W.x_mem ..)⟩

def H : Ternary F C.V C.Rows := ⟨fun i => C.slot i 0,fun i => C.slot i 1,fun i => C.slot i 2,
  fun i => W.a i.1 i.2,fun i => W.b i.1 i.2⟩

noncomputable abbrev dim := Module.finrank F C.H.Space

private theorem degree_pivot (j:C.V) : k ≤ (Finset.univ.filter fun i : C.Rows => C.H.u i = j).card := by
  classical
  let A := W.star C.E j
  let B := Finset.univ.filter fun i : C.Rows => C.H.u i = j
  have he (e : A) : e.1 ∈ C.E ∧ (j:κ) ∈ W.ends e := Finset.mem_filter.mp e.2
  let loc (e:A) : Fin 4 := (W.mem_ends.mp (he e).2).choose
  have spec (e:A) : W.x e.1 (loc e) = (j:κ) := (W.mem_ends.mp (he e).2).choose_spec
  let b (e:A) : C.Rows := (⟨e.1,(he e).1⟩,Equiv.swap 0 (loc e))
  have hb (e:A) : b e ∈ B := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply Subtype.ext
    change W.x e.1 (Equiv.swap 0 (loc e) 0) = _
    rw [Equiv.swap_apply_left, spec]
  refine (C.degree j j.2).trans (Finset.card_le_card_of_injective (s:=A) (t:=B) (f:=fun e => ⟨b e,hb e⟩) ?_)
  intro e f h
  exact Subtype.ext (congrArg (fun v : B => (v.1.1 : ρ)) h)

private theorem overlap (j h:C.V) (hne:h≠j) :
    (Finset.univ.filter fun i : C.Rows => j∈({C.H.u i,C.H.v i,C.H.w i}:Finset C.V) ∧
      h∈({C.H.u i,C.H.v i,C.H.w i}:Finset C.V)).card ≤ Fintype.card Perm := by
  classical
  let S := Finset.univ.filter fun i : C.Rows => j∈({C.H.u i,C.H.v i,C.H.w i}:Finset C.V) ∧
      h∈({C.H.u i,C.H.v i,C.H.w i}:Finset C.V)
  have help (i:C.Rows) (v:C.V) (hv:v∈({C.H.u i,C.H.v i,C.H.w i}:Finset C.V)) : (v:κ) ∈ W.ends i.1.val := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> apply x_mem
  change S.card ≤ _
  apply le_trans _ (Finset.card_univ : (Finset.univ : Finset Perm).card = _).le
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
  intro a ha b hb h
  obtain ⟨ha₁,ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁,hb₂⟩ := (Finset.mem_filter.mp hb).2
  apply Prod.ext _ h
  apply Subtype.ext
  exact W.same (fun hh => hne (Subtype.ext hh)) (help a _ ha₂) (help a _ ha₁) (help b _ hb₂) (help b _ hb₁)


theorem dim_le [CharZero F] (K:ℕ) (hk:0<k) (hn:Fintype.card κ≤K*k) :
    C.dim ≤ (4*(Fintype.card Perm)*K)^2 := by
  apply DesignBound.ternary_bound C.H.u C.H.v C.H.w C.H.a C.H.b ?_ K k (Fintype.card Perm) hk ?_ C.degree_pivot C.overlap
  · intro i; constructor <;> intro hz
    · exact (show (0:Fin 4) ≠ 1 by decide) (i.2.injective ((W.distinct i.1) (congrArg Subtype.val hz)))
    · exact (show (0:Fin 4) ≠ 2 by decide) (i.2.injective ((W.distinct i.1) (congrArg Subtype.val hz)))
  · exact (Fintype.card_le_of_injective _ Subtype.val_injective).trans hn


noncomputable def loss : ℝ := ((Finset.univ \ C.E).card : ℝ)/(k:ℝ)^2



noncomputable def old (G : W.Core k) (hV:G.V⊆C.V) (j:G.V) : C.H.Space := C.H.site ⟨j,hV j.2⟩

theorem old_models (G : W.Core k) (hV:G.V⊆C.V) (hE:G.E⊆C.E) : G.H.Models (C.old G hV) :=
  fun i => C.H.site_models (⟨i.1,hE i.1.2⟩,i.2)

private theorem clean_secant (G : W.Core k) (small : (C.V \ G.V).card < k) (j:C.V) :
    ∃ e ∈ C.E, (j:κ) ∈ W.ends e ∧ ∀ y ∈ W.ends e, y≠(j:κ) → y ∈ G.V := by
  classical
  by_contra! hn
  let A := W.star C.E j
  have bad (e:A) : ∃ y ∈ W.ends e, y≠(j:κ) ∧ y∉G.V := by
    obtain ⟨he,hj⟩ := Finset.mem_filter.mp e.2
    exact hn e he hj
  choose y hy hne hyg using bad
  let f (e:A) : (C.V \ G.V : Finset κ) := ⟨y e, Finset.mem_sdiff.mpr
    ⟨C.endpoints _ (Finset.mem_filter.mp e.2).1 (hy e),hyg e⟩⟩
  have hi : Function.Injective f := by
    intro e b h
    have heq : y e = y b := congrArg Subtype.val h
    apply Subtype.ext
    exact W.same (hne e).symm (Finset.mem_filter.mp e.2).2 (hy e) (Finset.mem_filter.mp b.2).2 (heq ▸ hy b)
  exact (not_lt_of_ge ((C.degree j j.2).trans (Finset.card_le_card_of_injective hi))) small


theorem span_old (G : W.Core k) (hV:G.V⊆C.V) (small:(C.V\G.V).card<k) :
    Submodule.span F (range (C.old G hV)) = ⊤ := by
  apply top_unique
  rw [← C.H.site_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨e,hem,hj,hy⟩ := C.clean_secant G small j
  obtain ⟨l,hl⟩ := W.mem_ends.mp hj
  let i : C.Rows := (⟨e,hem⟩,Equiv.swap 0 l)
  have heq : C.H.u i = j := by
    apply Subtype.ext
    change W.x e (Equiv.swap 0 l 0) = _
    rw [Equiv.swap_apply_left, hl]
  have keep (z:Fin 4) (hz:z ≠ 0) : C.H.site (C.slot i z) ∈ Submodule.span F (range (C.old G hV)) := by
    have inG : (C.slot i z:κ) ∈ G.V := hy _ (W.x_mem _ _) (fun hh => hz
      (i.2.injective (W.distinct e (hh.trans (congrArg Subtype.val heq).symm))))
    exact Submodule.subset_span ⟨⟨_,inG⟩,rfl⟩
  rw [←heq,C.H.site_models i]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (keep 1 (by decide))) (Submodule.smul_mem _ _ (keep 2 (by decide)))

theorem equiv_to_old (G : W.Core k) (hV:G.V⊆C.V) (hE:G.E⊆C.E) (small:(C.V\G.V).card<k)
    (bound:G.dim≤C.dim) (s:G.V→Fˣ) : ∃ A : (G.H.twist s).Space ≃ₗ[F] C.H.Space,
      ∀ i, A ((G.H.twist s).site i) = (s i:F) • C.old G hV i := by
  let q := fun i => (s i:F) • C.old G hV i
  have hq : (G.H.twist s).Models q := by
    intro i
    change (s (G.H.u i):F) • C.old G hV (G.H.u i) = _
    rw [C.old_models G hV hE i]
    simp [q,Ternary.twist,smul_add,smul_smul,mul_assoc]
  have hmax := G.H.rank_le_of_twist s (G.H.twist s).site (G.H.twist s).site_models
  rw [(G.H.twist s).site_span, finrank_top] at hmax
  exact (G.H.twist s).equiv_of_max hq ((Ternary.span_twist (C.old G hV) s).trans (C.span_old G hV small)) (hmax.trans bound)

def damage (P:Finset ρ) := (Finset.univ \ (C.E \ P)).card


structure Cut (K:ℕ) (P:Finset ρ) where
  G : W.Core k
  subV : G.V⊆C.V
  subE : G.E⊆C.E \ P
  small : (C.V\G.V).card<k
  lost : (Finset.univ\G.V).card*k ≤ 4*C.damage P
  cost : (Finset.univ\G.E).card ≤ (4*K+1)*C.damage P

theorem exists_cut (K:ℕ) (hk:0<k) (hn:Fintype.card κ≤K*k)
    (rich : ∀ x, 3*k ≤ (W.star Finset.univ x).card) (P:Finset ρ) (budget:16*C.damage P ≤ k*k) :
    Nonempty (C.Cut K P) := by
  classical
  let P' : Finset ρ := Finset.univ \ (C.E\P)
  change 16*P'.card ≤ k*k at budget
  obtain ⟨D,hD,G,hs,hends,bill,hcost,hdeg⟩ := Trim.retrim W.ends Finset.univ Finset.univ P'
    (Finset.subset_univ _) k 4 (Fintype.card κ) hk (by omega) (fun _ _ => Finset.subset_univ _)
    (fun e _ => W.width e) (fun x _ => rich x) (fun x _ => W.maxdegree _ x) (fun x _ y _ hxy => W.codegree _ hxy)
  have hs' : G⊆C.E\P := by simpa [P'] using hs
  have subV : Finset.univ\D⊆C.V := by
    intro x hx
    obtain ⟨e,he⟩ := Finset.card_pos.mp (hk.trans_le (hdeg x hx))
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp he
    exact C.endpoints _ (Finset.sdiff_subset (hs' h₁)) h₂
  have ltD : D.card<k := by
    by_contra! hh
    have sq := Nat.mul_le_mul_right k hh
    have kp : 0 < k*k := Nat.mul_pos hk hk
    omega
  let A : W.Core k := ⟨Finset.univ\D,G,hends,hdeg⟩
  have small : (C.V\A.V).card ≤ D.card := by
    apply Finset.card_le_card
    intro x hx
    have h := (Finset.mem_sdiff.mp hx).2
    simpa [A] using h
  have excess : D.card * Fintype.card κ ≤ (4*K)*P'.card := calc
    _ ≤ D.card*(K*k) := Nat.mul_le_mul_left _ hn
    _ = K*(D.card*k) := by ring
    _ ≤ K*(P'.card*4) := Nat.mul_le_mul_left _ bill
    _ = _ := by ring
  refine ⟨A,subV,hs',small.trans_lt ltD,?_,?_⟩
  · simpa [A,damage,P',mul_comm] using bill
  · change (Finset.univ\G).card ≤ (4*K+1)*P'.card
    calc
      _ ≤ _ := hcost
      _ ≤ P'.card + (4*K)*P'.card := Nat.add_le_add_left excess _
      _ = _ := by ring

namespace Cut
variable {C : W.Core k} {K:ℕ} {P:Finset ρ} (B:C.Cut K P)

def Rigid : Prop := B.G.dim ≤ C.dim

theorem agrees (h:B.Rigid) (s:B.G.V→Fˣ) : ∃ A : (B.G.H.twist s).Space ≃ₗ[F] C.H.Space,
    ∀ i, A ((B.G.H.twist s).site i) = (s i:F) • C.old B.G B.subV i :=
  C.equiv_to_old B.G B.subV (B.subE.trans Finset.sdiff_subset) B.small h s


theorem redraw {ι:Type*} [Fintype ι] (r:B.Rigid) (s:B.G.V→Fˣ) (g : F→ℝ)
    (hg : KernelRedraw.HeightRules g) (L:(ι→F)→ₗ[F] C.H.Space) (c:B.G.V→ι→F)
    (rep : ∀ i, L (c i) = (s i:F) • C.old B.G B.subV i) (T:ℝ) (hT:0≤T)
    (hc : ∀ j i, g (c j i) ≤ T) (ha : ∀ e, g ((B.G.H.twist s).a e) ≤ T)
    (hb : ∀ e, g ((B.G.H.twist s).b e) ≤ T) :
    ∃ A : C.H.Space ≃ₗ[F] (Fin C.dim→F), ∀ j i,
      g (A ((s j:F) • C.old B.G B.subV j) i) ≤ 4^(Fintype.card ι)*(5*T) := by
  let H := B.G.H.twist s
  obtain ⟨E,hE⟩ := B.agrees r s
  have hrep (i:B.G.V) : L (c i) = E (H.site i) := (rep i).trans (hE i).symm
  have model : H.Models (fun j => L (c j)) := by
    intro e
    simp only [hrep,H.site_models e,map_add,map_smul]
  have spanall : Submodule.span F (range (fun j => L (c j))) = ⊤ := by
    simp_rw [rep]; rw [Ternary.span_twist, C.span_old B.G B.subV B.small]
  obtain ⟨A,hA⟩ := KernelRedraw.ternary_redraw g hg L c H.u H.v H.w H.a H.b T hT hc ha hb model spanall
    (fun t ht => (B.G.H.rank_le_of_twist s (fun j => t (c j)) ht).trans r)
  exact ⟨A,fun j i => rep j ▸ hA j i⟩

end Cut

private theorem damage_le (P:Finset ρ) : C.damage P ≤ (Finset.univ\C.E).card + P.card := by
  apply (Finset.card_le_card (s:=Finset.univ \ (C.E\P)) (t:=(Finset.univ\C.E) ∪ P) ?_).trans (Finset.card_union_le ..)
  intro e he
  by_cases h:e∈P
  · exact Finset.mem_union_right _ h
  · have h' := (Finset.mem_sdiff.mp he).2
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hn => h' (Finset.mem_sdiff.mpr ⟨hn,h⟩)⟩)

end Core
end Web


theorem stable_lifts {F : Type*} [Field F] [CharZero F] {κ ρ : ℕ→Type*} [∀i,Fintype (κ i)]
    [∀i,Fintype (ρ i)] [∀i,DecidableEq (κ i)] [∀i,DecidableEq (ρ i)]
    (W : ∀ i, Web F (κ i) (ρ i)) (k : ℕ → ℕ) (K:ℕ) (hk : ∀ i, 0<k i)
    (hn : ∀ i, Fintype.card (κ i) ≤ K*k i) (deg : ∀ i x, 3*k i ≤ ((W i).star Finset.univ x).card) :
    ∃ (d:ℕ) (t : ℕ→ℕ) (C : ∀ j, (W (t j)).Core (k (t j))) (ε:ℝ), StrictMono t ∧ 0<ε ∧
      (∀ j, (C j).loss ≤ RobustCatalog.tol j ∧ (C j).dim = d) ∧
      ∀ j (P : Finset (ρ (t j))), RobustCatalog.tol j ≤ ε → (P.card:ℝ) ≤ ε*(k (t j):ℝ)^2 →
        ∃ B : (C j).Cut K P, B.Rigid := by
  let X (i:ℕ) := (W i).Core (k i)
  let full (i:ℕ) : X i := ⟨Finset.univ,Finset.univ,fun _ _ => Finset.subset_univ _,
    fun x _ => le_trans (by omega : k i ≤ 3*k i) (deg i x)⟩
  have tl (n:ℕ) : 0 < RobustCatalog.tol n := by dsimp [RobustCatalog.tol]; positivity
  have near (n:ℕ) : ∃ i≥n, ∃ x:X i, x.loss≤RobustCatalog.tol n := by
    refine ⟨n,le_rfl,full n,?_⟩; simpa [Web.Core.loss,full] using (tl n).le
  obtain ⟨N,d,hbound,t,C,ht,hC⟩ := RobustCatalog.stable_threshold (X:=X) (fun _ x => x.loss) (fun _ x => x.dim)
    near ⟨_,0,fun i _ x _ => x.dim_le K (hk i) (hn i)⟩
  let L : ℕ := 4*K+1
  let ε := min ((1:ℝ)/32) (RobustCatalog.tol N/(2*(L:ℝ)))
  have hLp : 0<(L:ℝ) := by dsimp [L]; positivity
  have he : 0<ε := lt_min (by norm_num) (div_pos (tl N) (by positivity))
  refine ⟨d,t,C,ε,ht,he,fun j => (hC j).2,fun j P hj hP => ?_⟩
  let i := t j
  have hkp : 0<(k i:ℝ)^2 := by have := hk i; positivity
  have hfirst : ((Finset.univ\(C j).E).card:ℝ) ≤ ε*(k i:ℝ)^2 :=
    (div_le_iff₀ hkp).mp (((hC j).2.1).trans hj)
  have hp : ((C j).damage P:ℝ) ≤ 2*ε*(k i:ℝ)^2 := by
    have h := (C j).damage_le P
    have h' : ((C j).damage P:ℝ) ≤ ((Finset.univ\(C j).E).card:ℝ) + P.card := by exact_mod_cast h
    change (P.card:ℝ) ≤ ε*(k i:ℝ)^2 at hP
    linarith
  have budget : 16*(C j).damage P ≤ k i*k i := by
    have hp₁ : 2*ε*(k i:ℝ)^2 ≤ ((1:ℝ)/16)*(k i:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ hkp.le; have hh : ε ≤ (1:ℝ)/32 := min_le_left _ _; linarith
    have budget' : 16*((C j).damage P:ℝ) ≤ (k i:ℝ)*(k i:ℝ) := by nlinarith [hp.trans hp₁]
    exact_mod_cast budget'
  obtain ⟨B⟩ := (C j).exists_cut K (hk i) (hn i) (deg i) P budget
  have cap : B.G.loss ≤ RobustCatalog.tol N := by
    apply (div_le_iff₀ hkp).mpr
    have cost : ((Finset.univ\B.G.E).card:ℝ) ≤ (L:ℝ)*((C j).damage P:ℝ) := by exact_mod_cast B.cost
    have hsmall : 2*ε*L ≤ RobustCatalog.tol N := by
      have := (le_div_iff₀ (show 0<2*(L:ℝ) by positivity)).mp (min_le_right ((1:ℝ)/32) (RobustCatalog.tol N/(2*(L:ℝ))))
      dsimp [ε]; linarith
    calc
      _ ≤ _ := cost
      _ ≤ (L:ℝ)*(2*ε*(k i:ℝ)^2) := mul_le_mul_of_nonneg_left hp hLp.le
      _ = (2*ε*L)*(k i:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hkp.le
  exact ⟨B,(hbound i (hC j).1 B.G cap).trans_eq (hC j).2.2.symm⟩

end Erdos101.FourLift
