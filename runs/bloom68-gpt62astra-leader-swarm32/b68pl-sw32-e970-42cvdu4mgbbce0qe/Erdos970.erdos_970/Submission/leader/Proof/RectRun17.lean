import Submission.Proof.ActualHost17
import Submission.Proof.PivotInput21
/-! Instantiate the geometric and menu budgets of the actual host extractor on the canonical
key of a dense rectangle. The common gcd, first and second arms, and observed pair set are
not altered. Number of cuts and their actual positions may depend on the outer height. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RectRun17
open Finset Filter ShelfFiscal17 DivEnergy17 ShellPrice17 BookCost17 ActualHost17 Box21
open Brun18.DelMeso Brun18.DelMeso.Keys
noncomputable section
open scoped Classical

attribute [local irreducible] Meso17.scale Meso17.upper Meso17.lower Meso17.wheel Meso17.head Meso17.tags
  band gridW meshBase w low lease price threshold

/-- Canonical macro key; `a` is the left *signed physical* endpoint. -/
def run (a : ℤ) (H g j W : ℕ) (bad : Finset Pair) (t : Box21.Key) : Run :=
  {b := -a, Y := H, A := 2^t.2.1, g := t.1, S := W.primesLE,
   E := survivors (2^t.2.2) (2^t.2.2) W.primesLE, B := edges bad t, θ := threshold g j H}

def graphN (t : Box21.Key) := 4*t.1*(2^t.2.1)*(2^t.2.2)

/-- One `LowPoly` function for both all true key menus and the height-to-area loss. -/
def budget (T L H : ℕ) := (low H)^2*(low H*((w H)^L+1)+1)+4*(2*w H)^T

theorem budget_poly (T L : ℕ) : LowPoly (budget T L) :=
  ((lp_low.pow 2).mul ((lp_low.mul ((lp_w.pow L).add (lp_const 1))).add (lp_const 1))).add
  ((lp_const 4).mul (((lp_const 2).mul lp_w).pow T))

lemma arm_eq (S:Finset ℕ) (i:ℕ) : arm (avoids S) i = survivors (2^i) (2^i) S := by
  ext n
  simp only [arm, Finset.mem_filter, Finset.mem_Ico, mem_survivors, avoids, two_mul, and_assoc]

/-- Uniformly for ALL sampled periods, even if chosen after the bad box. -/
lemma affordable {g:ℕ} (hg:0<g) (T L C:ℕ) :
    ∀ᶠH:ℕ in atTop,∀s∈band 5 H,∀m:ℕ,(m:ℝ) ≤ Real.exp (C*(gridW g H:ℝ)) →
    (menu m ((Meso17.shell s).sup id * ((gridW g H)^L+1))).card ≤ budget T L H := by
  have lg : ∀ᶠH:ℕ in atTop, (1:ℝ) ≤ Real.log (w H:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp wheeltop)).eventually_ge_atTop 1
  filter_upwards [Meso17.scale_tends.eventually (Meso17.cheap_core C),lg] with H hp l1 s hs m pay
  have v : gridW g H ≤ w H := gridW_le hg H
  have mc : m ≤ low H := by
    have h1 : C*(gridW g H:ℝ) ≤ C*(w H:ℝ)*Real.log (w H:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast v : (gridW g H:ℝ)≤w H) (Nat.cast_nonneg (α:=ℝ) C),
        mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) l1) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) (w H)))]
    have m1 : m ≤ Meso17.lower 5 (Meso17.scale H) := by
      exact_mod_cast ((pay.trans (Real.exp_le_exp.mpr h1)).trans_lt (by simpa only [w] using hp : _ < (Meso17.lower 5 (Meso17.scale H):ℝ))).le
    exact m1.trans ((shell_bounds hs).1.trans (radius_low hs))
  have qcap : (Meso17.shell s).sup id ≤ low H := by
    apply Finset.sup_le
    intro p h; unfold low; exact (Meso17.tags_spec (a:=5) (n:=Meso17.scale H) (by unfold Meso17.tags Meso17.shells; exact mem_biUnion.mpr ⟨s,by simpa only [band] using hs,h⟩)).2.2
  exact (menu_card ..).trans ((Nat.mul_le_mul (Nat.pow_le_pow_left mc _) (Nat.succ_le_succ (Nat.mul_le_mul qcap (Nat.succ_le_succ (Nat.pow_le_pow_left v L))))).trans (Nat.le_add_right ..))

/-- Only the genuine output of the diagnostic family, at exactly the canonical run.
Period positivity and the exponential cap come together from sampled finite sets. -/
structure Tests {κ:Type*} (x:Run) (d:Scheme ℕ κ) (H g j C:ℕ) : Prop where
  bands : d.bands=band 5 H
  probes : d.probes=Meso17.shell
  levels : d.level=radius
  count : d.tests.card≤(gridW g H)^j
  prices : ∀s∈d.bands,∀k∈d.tests,0<d.period s k ∧ (d.period s k:ℝ) ≤ Real.exp (C*(gridW g H:ℝ))
  hit : ∀y∈x.B,∀s∈d.bands,∀q∈d.probes s,q∣y.1 → ∃k∈d.tests,
    d.test s k q (length x.b x.Y (CloudBook.stride x.g y)) (trueRow x.b (d.period s k) (CloudBook.stride x.g y))
  rare : ∀s∈d.bands,∀k∈d.tests,∀y∈x.active d s k,∀q∈d.probes s,
    (catalog (d.test s k q) (d.period s k) q (x.sig d s k y)).card * (gridW g H)^(2*(j+2)+8) ≤ q

/-- Only input arithmetic inequalities here are the single shelf price and the three
macro height bounds applying to the *same* key `t`; our eventual theorem supplies them. -/
theorem pack {κ:Type*} {H g j W T L C:ℕ} {bad:Finset Pair} {a:ℤ} {t:Box21.Key} {α:ℝ}
    (hg:0<g) (pos:0<gridW g H) (hW:W≤(gridW g H)^2)
    (den:Dense bad H.sqrt (depth (gridW g H) T) (avoids W.primesLE) α t)
    (len:∀u∈edges bad t,length (-a) H (t.1*u.1*u.2)≤(gridW g H)^L)
    (A:H≤(2^t.2.1)^4) (B:H≤(2^t.2.2)^4) (N:graphN t≤H^4)
    (fee:∀s∈band 5 H,∀m:ℕ,(m:ℝ)≤Real.exp (C*(gridW g H:ℝ)) →
      (menu m ((Meso17.shell s).sup id*((gridW g H)^L+1))).card ≤ budget T L H)
    {d:Scheme ℕ κ} (test:Tests (run a H g j W bad t) d H g j C) :
    Instance H g j 4 (graphN t) (2^t.2.2) ((gridW g H)^L) (budget T L) α (run a H g j W bad t) d := by
  have gp:=den.level.1
  have gsz:= (den.macro pos).1
  have gM : 4*t.1≤budget T L H := by
    unfold budget
    apply le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left _ (gsz.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (gridW_le hg H)) _))
  have lo : 2^t.2.1 ≤ graphN t := by
    unfold graphN
    calc _ ≤ 4*t.1*(2^t.2.1) := Nat.le_mul_of_pos_left _ (by positivity)
         _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨A,B,A.trans (Nat.pow_le_pow_left lo _),N,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gM),
    fun p hp=>⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1.trans hW⟩,Subset.rfl,?_,?_,
    test.bands,test.levels,test.probes,test.count,fun s hs k hk=>(test.prices s hs k hk).1,?_,gp,rfl,?_,test.hit,test.rare⟩
  · simpa only [run,arm_eq] using den.natural
  · simpa only [run,arm_eq] using den.density.le
  · intro s hs k hk
    rw [test.probes]; exact fee s (test.bands ▸ hs) _ (test.prices s hs k hk).2
  · refine ⟨by unfold run threshold; positivity,?_⟩
    intro u hu
    have huv := mem_product.mp (den.natural hu)
    have h1 := mem_Ico.mp (mem_filter.mp huv.1).1
    have h2 := mem_Ico.mp (mem_filter.mp huv.2).1
    have u1 : 0<u.1 := (by positivity: 0<2^t.2.1).trans_le h1.1
    have u2 : 0<u.2 := (by positivity: 0<2^t.2.2).trans_le h2.1
    refine ⟨Nat.mul_pos (Nat.mul_pos gp u1) u2,?_,?_⟩
    · calc _ ≤ t.1*(2*2^t.2.1)*(2*2^t.2.2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1.2.le) h2.2.le
           _ = _ := by unfold graphN; ring
    · exact len u hu

end
end Erdos970.RectRun17
