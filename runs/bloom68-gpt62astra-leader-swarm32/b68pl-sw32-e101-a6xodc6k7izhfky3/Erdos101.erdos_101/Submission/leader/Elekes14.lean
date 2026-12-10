import FormalConjecturesUtil
import Submission.RichGrid25


/-! Extract a symmetric set of bounded powers from a set of small quotient in an arbitrary group. -/
namespace Erdos101.Group14
open Finset
open scoped Pointwise BigOperators Combinatorics.Additive
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G]

def support (S : Finset G) (h : G) := S.filter (fun b => h*b ∈ S)

def core (S : Finset G) (K : ℕ) := (S*S⁻¹).filter fun h => S.card ≤ 2*K*(support S h).card

private lemma support_mem {S : Finset G} {h b : G} (hb : b ∈ support S h) :
    b ∈ S ∧ h * b ∈ S := mem_filter.mp hb

private lemma rep_iff {c b h : G} : c * b⁻¹ = h ↔ h * b = c := by
  constructor
  · rintro rfl; group
  · intro hh; rw [← hh]; group

lemma support_sum (S : Finset G) : ∑ h ∈ S*S⁻¹, (support S h).card = S.card^2 := by
  classical
  let f (p : G×G) := p.1*p.2⁻¹
  calc
    _ = ∑ h ∈ S*S⁻¹, ((S ×ˢ S).filter (fun p => f p = h)).card := by
      refine sum_congr rfl ?_
      intro h hh
      apply card_bij' (fun b _ => (h*b,b)) (fun p _ => p.2)
      · intro b hb
        have hb := support_mem hb
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hb.2,hb.1⟩, rep_iff.mpr rfl⟩
      · rintro ⟨c,b⟩ hp
        have ⟨hs,he⟩ := mem_filter.mp hp
        rcases mem_product.mp hs with ⟨hc,hb⟩
        exact mem_filter.mpr ⟨hb, (rep_iff.mp he) ▸ hc⟩
      · intro b _; rfl
      · rintro ⟨c,b⟩ hp
        exact Prod.ext (rep_iff.mp (mem_filter.mp hp).2) rfl
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product, sq]
      exact fun x hx => mul_mem_mul (mem_product.mp hx).1 (inv_mem_inv (mem_product.mp hx).2)

lemma support_energy (S : Finset G) : Eₘ[S⁻¹,S] = ∑ h ∈ S*S⁻¹, (support S h).card^2 := by
  classical
  let U := ((S⁻¹ ×ˢ S⁻¹) ×ˢ S ×ˢ S).filter fun x => x.1.1*x.2.1=x.1.2*x.2.2
  let φ (x : (G × G) × (G × G)) : G := x.1.2⁻¹*x.1.1
  have maps : ∀ x ∈ U, φ x ∈ S*S⁻¹ := by
    rintro ⟨⟨a,b⟩,c,d⟩ hx
    have hh := mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1
    exact mul_mem_mul (by simpa using hh.2) hh.1
  calc
    _ = U.card := rfl
    _ = ∑ h ∈ S*S⁻¹, (U.filter (fun x => φ x = h)).card := by
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr maps]
    _ = _ := by
      refine sum_congr rfl ?_
      intro h hh
      rw [sq, ← card_product]
      symm
      apply card_bij' (fun p _ => ((p.1⁻¹,(h*p.1)⁻¹),(p.2,h*p.2))) (fun x _ => (x.1.1⁻¹,x.2.1))
      · rintro ⟨b,c⟩ hp
        obtain ⟨hb,hc⟩ := mem_product.mp hp
        obtain ⟨hb,hb'⟩ := support_mem hb
        obtain ⟨hc,hc'⟩ := support_mem hc
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨inv_mem_inv hb, inv_mem_inv hb'⟩, mem_product.mpr ⟨hc,hc'⟩⟩, ?_⟩, ?_⟩
        · simp [mul_assoc]
        · simp [φ, mul_assoc]
      · rintro ⟨⟨a,b⟩,c,d⟩ hp
        obtain ⟨hx,hφ⟩ := mem_filter.mp hp
        obtain ⟨hs,he⟩ := mem_filter.mp hx
        obtain ⟨hab,hcd⟩ := mem_product.mp hs
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        obtain ⟨hc,hd⟩ := mem_product.mp hcd
        change b⁻¹*a=h at hφ
        change a*c=b*d at he
        refine mem_product.mpr ⟨mem_filter.mpr ⟨by simpa using ha, ?_⟩, mem_filter.mpr ⟨hc,?_⟩⟩
        · simpa [← hφ, mul_assoc] using (show b⁻¹ ∈ S by simpa using hb)
        · simpa [← hφ, mul_assoc, he] using hd
      · intro p _; simp
      · rintro ⟨⟨a,b⟩,c,d⟩ hp
        have hh := (mem_filter.mp hp).2
        have he := (mem_filter.mp (mem_filter.mp hp).1).2
        change b⁻¹*a=h at hh
        change a*c=b*d at he
        simp [← hh, mul_assoc, he]

lemma core_large (S : Finset G) {K : ℕ} (hS : S.Nonempty)
    (hm : (S⁻¹*S).card ≤ K * S.card) : S.card ≤ 2*K*(core S K).card := by
  classical
  let n := S.card
  let U := S*S⁻¹
  let r := fun h => (support S h).card
  let H := core S K
  have hpos : 0 < n := hS.card_pos
  have he := le_card_mul_mul_mulEnergy S⁻¹ S
  rw [card_inv, support_energy] at he
  have hE : n^3 ≤ K * ∑ h ∈ U, r h ^ 2 := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hpos
    calc
      _ = n^2 * n^2 := by ring
      _ ≤ _ := he
      _ ≤ _ := (Nat.mul_le_mul_right _ hm).trans (by dsimp [n,r,U]; ring_nf; rfl)
  have hterm : ∀ h ∈ U, 2*K*r h^2 ≤ n*r h + (if h∈H then 2*K*n^2 else 0) := by
    intro h hh
    have hr : r h ≤ n := card_filter_le _ _
    by_cases hi : h ∈ H
    · simp only [hi, if_true]
      exact le_add_of_le_right <| Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    · simp only [hi, if_false, add_zero]
      have hj : 2*K*r h ≤ n := le_of_lt <| lt_of_not_ge fun hj => hi (mem_filter.mpr ⟨hh, hj⟩)
      simpa [sq,mul_assoc] using Nat.mul_le_mul_right (r h) hj
  have hsum := sum_le_sum hterm
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hcard : (U.filter fun h => h∈H) = H := by ext h; simp [U, H, core]
  have htotal : (∑ h ∈ U, if h∈H then 2*K*n^2 else 0) = H.card*(2*K*n^2) := by
    rw [← sum_filter]; simp [hcard]
  have hs := support_sum S
  change ∑ h ∈ U, r h = n^2 at hs
  rw [hs, htotal] at hsum
  have hf : n^2*n ≤ n^2*(2*K*H.card) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hf (sq_pos_of_pos hpos)

lemma core_pow (S : Finset G) {K : ℕ} (hS : S.Nonempty)
    (hm : (S⁻¹*S).card ≤ K * S.card) (j : ℕ) :
    ((core S K)^j).card ≤ (2*K*K)^j*K*S.card := by
  classical
  let H := core S K
  let V := S⁻¹*S
  let D := fun i : ℕ => S⁻¹*(H^i*S)
  have ht (i : ℕ) {w : G} (hw : w ∈ D (i+1)) :
      S.card ≤ 2*K*((V ×ˢ D i).filter (fun p => p.1*p.2=w)).card := by
    change w ∈ S⁻¹*(H^(i+1)*S) at hw
    rw [pow_succ', mul_assoc] at hw
    obtain ⟨a,ha,t,ht,rfl⟩ := mem_mul.mp hw
    obtain ⟨h,hh,z,hz,rfl⟩ := mem_mul.mp ht
    have hr := (mem_filter.mp hh).2
    apply hr.trans <| Nat.mul_le_mul_left _ ?_
    apply card_le_card_of_injOn (fun b => (a*(h*b), b⁻¹*z))
    · intro b hb
      obtain ⟨hb,hb'⟩ := support_mem hb
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul ha hb', mul_mem_mul (inv_mem_inv hb) hz⟩, ?_⟩
      simp [mul_assoc]
    · intro b hb c hc he
      exact mul_left_cancel <| mul_left_cancel (congrArg Prod.fst he)
  have hrec (i : ℕ) : (D (i+1)).card ≤ (2*K*K)*(D i).card := by
    have hh := sum_le_sum (fun w (hw : w∈D (i+1)) => ht i hw)
    simp only [sum_const, Nat.nsmul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at hh
    apply Nat.le_of_mul_le_mul_right (c := S.card) _ hS.card_pos
    calc
      _ ≤ _ := hh
      _ ≤ 2*K*(V ×ˢ D i).card := Nat.mul_le_mul_left _ (card_filter_le _ _)
      _ = 2*K*(V.card*(D i).card) := by rw [card_product]
      _ ≤ 2*K*((K*S.card)*(D i).card) := by gcongr
      _ = _ := by ring
  have hd (i : ℕ) : (D i).card ≤ (2*K*K)^i*K*S.card := by
    induction i with
    | zero => simpa [D] using hm
    | succ i hi => calc
        _ ≤ _ := hrec i
        _ ≤ _ := Nat.mul_le_mul_left _ hi
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨s,hs⟩ := hS
  refine le_trans ?_ (hd j)
  apply card_le_card_of_injOn fun h => s⁻¹*(h*s)
  · intro h hH
    exact mul_mem_mul (inv_mem_inv hs) (mul_mem_mul hH hs)
  · intro _ _ _ _ he
    exact mul_right_cancel (mul_left_cancel he)

private lemma support_card_inv (S : Finset G) (h : G) : (support S h⁻¹).card = (support S h).card := by
  apply card_bij' (fun b _ => h⁻¹*b) (fun b _ => h*b)
  · intro b hb
    have hb := support_mem hb
    exact mem_filter.mpr ⟨hb.2, by simpa using hb.1⟩
  · intro b hb
    have hb := support_mem hb
    exact mem_filter.mpr ⟨hb.2, by simpa using hb.1⟩
  all_goals simp

lemma inv_core (S : Finset G) (K : ℕ) : (core S K)⁻¹=core S K := by
  ext h
  change _ ↔ _
  rw [Finset.mem_inv']
  simp only [core, mem_filter, support_card_inv]
  have hh : (S*S⁻¹)⁻¹=S*S⁻¹ := by simp
  rw [← mem_inv', hh]

lemma one_core (S : Finset G) {K : ℕ} (hS : S.Nonempty) (hk : 0 < K) : (1:G)∈core S K := by
  obtain ⟨s,hs⟩ := hS
  refine mem_filter.mpr ⟨?_,?_⟩
  · simpa using mul_mem_mul hs (inv_mem_inv hs)
  · suffices (support S 1)=S by
      rw [this]; exact Nat.le_mul_of_pos_left _ (by omega)
    ext x; simp [support]

lemma core_intersection (S : Finset G) {K : ℕ} (hS : S.Nonempty)
    (hm : (S⁻¹*S).card ≤ K*S.card) :
    ∃ b∈S, S.card ≤ (2*K)^2 * ((core S K).filter (fun h => h*b ∈ S)).card := by
  classical
  let H := core S K
  have hh (h) (hH : h∈H) : S.card ≤ 2*K*(support S h).card := (mem_filter.mp hH).2
  have hsum : H.card * S.card ≤ ∑ b∈S, 2*K*(H.filter fun h => h*b∈S).card := by
    calc
      _ = ∑ h ∈ H, S.card := by simp
      _ ≤ ∑ h ∈ H, 2*K*(support S h).card := sum_le_sum hh
      _ = _ := by
        simp only [support, card_filter, mul_sum]
        exact sum_comm
  obtain ⟨b,hb,hB⟩ : ∃ b∈S, H.card ≤ 2*K*(H.filter fun h => h*b∈S).card := by
    by_contra! hn
    have hlt := sum_lt_sum_of_nonempty hS hn
    simp only [sum_const, Nat.nsmul_eq_mul] at hlt
    nlinarith
  exact ⟨b,hb, (core_large S hS hm).trans <| (Nat.mul_le_mul_left (2*K) hB).trans <| by dsimp [H]; ring_nf; rfl⟩

end
end Erdos101.Group14

/-! A small-power subset of the group of real affine automorphisms has few slopes or a common fixed point. -/
namespace Erdos101.Group14
open Finset
open scoped Pointwise BigOperators
noncomputable section

/-- The linear-size bound on rich affine maps in ordered grids (proved in `RichGrid25.rich_bound`). -/
def HasGridBound : Prop := ∀ {K n : ℕ}, 0 < K → 4*K ≤ n → ∀ {A B : Finset ℝ}, A.card ≤ n → B.card ≤ n →
    ∀ F : Finset (ℝ × ℝ), (∀ f ∈ F, n ≤ K*(A.filter fun x => f.1*x+f.2∈B).card) →
      F.card ≤ 2*((2*K)*(8*K)^2)*n

@[ext] structure Aff where
  slope : ℝ
  shift : ℝ
  hn : slope ≠ 0
  deriving DecidableEq

namespace Aff
instance : One Aff := ⟨⟨1,0,one_ne_zero⟩⟩
instance : Mul Aff := ⟨fun f g => ⟨f.slope*g.slope, f.slope*g.shift+f.shift, mul_ne_zero f.hn g.hn⟩⟩
instance : Inv Aff := ⟨fun f => ⟨f.slope⁻¹, -(f.slope⁻¹*f.shift), inv_ne_zero f.hn⟩⟩
@[simp] lemma slope_one : (1:Aff).slope = 1 := rfl
@[simp] lemma shift_one : (1:Aff).shift = 0 := rfl
@[simp] lemma slope_mul (f g : Aff) : (f*g).slope = f.slope*g.slope := rfl
@[simp] lemma shift_mul (f g : Aff) : (f*g).shift = f.slope*g.shift+f.shift := rfl
@[simp] lemma slope_inv (f : Aff) : f⁻¹.slope = f.slope⁻¹ := rfl
@[simp] lemma shift_inv (f : Aff) : f⁻¹.shift = -(f.slope⁻¹*f.shift) := rfl
instance : Group Aff := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp <;> ring)
  (fun a => by ext <;> simp)
  (fun a => by ext <;> simp [a.hn])

def act (f : Aff) (x : ℝ) := f.slope*x+f.shift
@[simp] lemma act_one (x : ℝ) : act 1 x=x := by simp [act]
@[simp] lemma act_mul (f g : Aff) (x : ℝ) : act (f*g) x=act f (act g x) := by simp [act]; ring
lemma act_inj (f : Aff) : Function.Injective (act f) := by
  intro x y h
  exact (mul_left_cancel₀ f.hn) (add_right_cancel h)

def tr (t : ℝ) : Aff := ⟨1,t,one_ne_zero⟩
@[simp] lemma slope_tr (t : ℝ) : (tr t).slope=1 := rfl
@[simp] lemma shift_tr (t : ℝ) : (tr t).shift=t := rfl
lemma tr_inj : Function.Injective tr := fun x y h => congrArg shift h
@[simp] lemma tr_zero : tr 0=1 := rfl
@[simp] lemma tr_add (x y : ℝ) : tr (x+y)=tr x*tr y := by ext <;> simp <;> ring
@[simp] lemma tr_neg (x : ℝ) : tr (-x)=(tr x)⁻¹ := by ext <;> simp
lemma tr_of_one {g : Aff} (hg : g.slope=1) : tr g.shift=g := by ext <;> simp [hg]
lemma conj_tr (g : Aff) (t : ℝ) : g*tr t*g⁻¹=tr (g.slope*t) := by
  ext <;> simp [g.hn] <;> field_simp <;> ring

lemma abelian_of_comm (H : Finset Aff) (hab : ∀ f∈H, ∀ g∈H, f*g=g*f) :
    (∀ f ∈ H, f.slope=1) ∨ ∃ c : ℝ, ∀ f ∈ H, act f c = c := by
  rw [or_iff_not_imp_left]
  intro hno
  push_neg at hno
  obtain ⟨g,hg,hne⟩ := hno
  refine ⟨g.shift/(1-g.slope), ?_⟩
  intro f hf
  have he := congrArg shift (hab f hf g hg)
  simp only [shift_mul] at he
  dsimp [act]
  field_simp [sub_ne_zero.mpr hne.symm]
  nlinarith

def transSet (H : Finset Aff) := (H.filter (fun f => f.slope=1)).image shift

lemma mem_transSet {H : Finset Aff} {t : ℝ} : t∈transSet H ↔ tr t ∈ H := by
  constructor
  · rintro ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact tr_of_one (mem_filter.mp hf).2 ▸ (mem_filter.mp hf).1
  · intro ht
    exact mem_image.mpr ⟨tr t,mem_filter.mpr ⟨ht, rfl⟩,rfl⟩

private def rep (H : Finset Aff) (r : ℝ) :=
  if h : ∃ f∈H, f.slope=r then h.choose else 1
private lemma rep_spec {H : Finset Aff} {r : ℝ} (hr : r∈H.image slope) : rep H r∈H ∧ (rep H r).slope=r := by
  have h := mem_image.mp hr
  simpa only [rep, dif_pos h] using h.choose_spec

lemma trans_upper (H : Finset Aff) (k : ℕ) :
    (H.image slope).card * (transSet (H^k)).card ≤ (H^(k+1)).card := by
  classical
  rw [← card_product, pow_succ]
  let f := fun p : ℝ×ℝ => tr p.2 * rep H p.1
  apply card_le_card_of_injOn f
  · intro p hp
    exact mul_mem_mul (mem_transSet.mp (mem_product.mp hp).2) (rep_spec (mem_product.mp hp).1).1
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hh
    have ha := (rep_spec (mem_product.mp hp).1).2
    have hc := (rep_spec (mem_product.mp hq).1).2
    change tr b * rep H a=tr d*rep H c at hh
    have he : a=c := by simpa [ha, hc] using congrArg slope hh
    subst c
    exact Prod.ext rfl (tr_inj (mul_right_cancel hh))

lemma trans_lower (H : Finset Aff) (h1 : (1:Aff)∈H) (hs : H⁻¹=H) :
    H.card ≤ (H.image slope).card*(transSet (H^6)).card := by
  classical
  rw [← card_product]
  let f := fun g : Aff => (g.slope,(g*(rep H g.slope)⁻¹).shift)
  have pr (g) (hg : g∈H) : (g*(rep H g.slope)⁻¹).slope=1 := by
    have hh := (rep_spec (mem_image_of_mem slope hg)).2
    simp [hh,g.hn]
  apply card_le_card_of_injOn f
  · intro g hg
    have hh := rep_spec (mem_image_of_mem slope hg)
    refine mem_product.mpr ⟨mem_image_of_mem slope hg, mem_transSet.mpr ?_⟩
    rw [tr_of_one (pr _ hg)]
    apply pow_subset_pow_right h1 (show 2 ≤ 6 by decide)
    rw [sq]
    exact mul_mem_mul hg (by simpa only [hs] using inv_mem_inv hh.1)
  · intro g hg u hu hgu
    have ha : g.slope=u.slope := congrArg Prod.fst hgu
    have hb : (g*(rep H g.slope)⁻¹).shift=(u*(rep H u.slope)⁻¹).shift := congrArg Prod.snd hgu
    have hA : g*(rep H g.slope)⁻¹=u*(rep H u.slope)⁻¹ := Aff.ext ((pr _ hg).trans (pr _ hu).symm) hb
    rw [← ha] at hA
    exact mul_right_cancel hA

lemma noncomm_trans (H : Finset Aff) (hs : H⁻¹=H) {f g : Aff} (hf : f∈H) (hg : g∈H) (hne : f*g≠g*f) :
    ∃ u : ℝ, u≠0 ∧ tr u ∈ H^4 := by
  let c := f*g*(g*f)⁻¹
  have hc : c.slope=1 := by dsimp [c]; field_simp [f.hn,g.hn] <;> ring
  have hmem : c∈H^4 := by
    have : 4 = 2+2 := rfl
    rw [this,pow_add,sq]
    apply mul_mem_mul (mul_mem_mul hf hg)
    simp only [mul_inv_rev]
    exact mul_mem_mul (hs ▸ inv_mem_inv hf) (hs ▸ inv_mem_inv hg)
  refine ⟨c.shift, ?_, tr_of_one hc ▸ hmem⟩
  intro he
  have hh : c=1 := Aff.ext hc he
  exact hne ((mul_inv_eq_one.mp hh) : f*g=g*f)

lemma many_conj (H : Finset Aff) (hs : H⁻¹=H) {u : ℝ} (hu : u≠0) (hm : tr u∈H^4) :
    (H.image slope).card ≤ (transSet (H^6)).card := by
  classical
  apply card_le_card_of_injOn (fun r => r*u)
  · intro r hr
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
    change f.slope*u ∈ transSet (H^6)
    rw [mem_transSet, ← conj_tr]
    have : 6 = (1+4)+1 := rfl
    rw [this, pow_add H (1+4) 1, pow_add, pow_one]
    exact mul_mem_mul (mul_mem_mul hf hm) (hs ▸ inv_mem_inv hf)
  · exact (mul_left_injective₀ hu).injOn

def off (T : Finset ℝ) (r : ℝ) := (T ×ˢ T).image (fun (p:ℝ×ℝ) => p.2-r*p.1)

def popOff (T : Finset ℝ) (r : ℝ) (L : ℕ) := (off T r).filter (fun b => T.card ≤ (2*L) * (T.filter (fun x => r*x+b∈T)).card)

lemma off_hits (T : Finset ℝ) (r : ℝ) :
    ∑ b ∈ off T r, (T.filter fun x => r*x+b∈T).card = T.card^2 := by
  classical
  let f := fun (p:ℝ×ℝ) => p.2-r*p.1
  calc
    _ = ∑ b ∈ off T r, ((T×ˢT).filter fun p => f p=b).card := by
      refine sum_congr rfl ?_
      intro b hb
      apply card_bij' (fun x _ => (x,r*x+b)) (fun p _ => p.1)
      · intro x hx
        exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hx), by dsimp [f]; ring⟩
      · rintro ⟨x,y⟩ hp
        have ⟨hxy,he⟩ := mem_filter.mp hp
        have hs := mem_product.mp hxy
        dsimp [f] at he
        simpa [← he] using hs
      · intro; simp
      · rintro ⟨x,y⟩ hp
        have he := (mem_filter.mp hp).2
        dsimp [f] at he
        simp [← he]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr,card_product,sq]
      exact fun p hp => mem_image_of_mem _ hp

lemma many_popOff (T : Finset ℝ) (hT : T.Nonempty) {L : ℕ} (hL : 0<L) (r : ℝ)
    (hm : (off T r).card ≤ L*T.card) : T.card ≤ 2*(popOff T r L).card := by
  classical
  let n := T.card
  let f := fun b => (T.filter fun x => r*x+b∈T).card
  let P := popOff T r L
  have hp : 0<n := hT.card_pos
  have hh (b) (hb : b ∈ off T r) : 2*L*f b ≤ n + (if b∈P then 2*L*n else 0) := by
    by_cases hi : b∈P
    · simp only [hi,if_true]
      exact le_add_of_le_right (Nat.mul_le_mul_left _ (card_filter_le _ _))
    · simp only [hi,if_false,add_zero]
      exact le_of_lt (lt_of_not_ge fun hn => hi (mem_filter.mpr ⟨hb,hn⟩))
  have hs := sum_le_sum hh
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at hs
  have hcard : ((off T r).filter fun h => h∈P) = P := by ext; simp [P,popOff]
  have he : (∑ b∈off T r, if b∈P then 2*L*n else 0) = P.card * (2*L*n) := by rw [← sum_filter]; simp [hcard]
  have hh' := off_hits T r
  change (∑ b ∈ off T r, f b)=n^2 at hh'
  rw [hh', he] at hs
  have := Nat.mul_le_mul_right n hm
  change _ ≤ L*n*n at this
  have hhMul : (L*n)*n ≤ (L*n)*(2*P.card) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hhMul (mul_pos hL hp)

lemma few_scalars (hgrid : HasGridBound) (T A : Finset ℝ) {L : ℕ} (hL : 0<L) (hn : 8*L ≤ T.card)
    (hm : ∀ r∈A, (off T r).card ≤ L*T.card) : A.card ≤ 4*((2*(2*L))*(8*(2*L))^2) := by
  classical
  let F := A.biUnion fun r => (popOff T r L).image (fun b => (r,b))
  have href : ∀ f∈F, T.card ≤ (2*L)*(T.filter (fun x => f.1*x+f.2∈T)).card := by
    intro f hf
    obtain ⟨r,hr,hh⟩ := mem_biUnion.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
    exact (mem_filter.mp hb).2
  have hcount := hgrid (K:=2*L) (n:=T.card) (by omega) (by omega) (A:=T) (B:=T) le_rfl le_rfl F href
  have hp : 0<T.card := by omega
  have hsum : F.card = ∑ r∈A, (popOff T r L).card := by
    rw [show F = A.biUnion _ from rfl, card_biUnion]
    · exact sum_congr rfl (fun r hr => card_image_of_injective _ (fun _ _ he => Prod.mk.inj he |>.2))
    · intro r hr s hs hne
      apply disjoint_left.mpr
      intro p hpr hps
      obtain ⟨b,_,rfl⟩ := mem_image.mp hpr
      obtain ⟨b',_,he⟩ := mem_image.mp hps
      exact hne (Prod.mk.inj he).1.symm
  have hlow := sum_le_sum fun r (hr:r∈A) => many_popOff T (card_pos.mp hp) hL r (hm r hr)
  rw [sum_const,Nat.nsmul_eq_mul, ← mul_sum, ← hsum] at hlow
  exact Nat.le_of_mul_le_mul_right (c:=T.card) (hlow.trans ((Nat.mul_le_mul_left 2 hcount).trans (by ring_nf; rfl))) hp

lemma off_trans_sub (H : Finset Aff) (hs : H⁻¹=H) {r : ℝ} (hr : r∈H.image slope) :
    off (transSet (H^6)) r ⊆ transSet (H^14) := by
  classical
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
  rintro t ht
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  rw [mem_transSet] at ha hb ⊢
  have he : tr (b-g.slope*a)=tr b * (g*(tr a)⁻¹*g⁻¹) := by
    rw [← tr_neg,conj_tr, ← tr_add]; congr 1; ring
  rw [he]
  have hj : 14=6+((1+6)+1) := rfl
  rw [hj,pow_add H 6 _, pow_add H (1+6) _, pow_add, pow_one]
  refine mul_mem_mul hb (mul_mem_mul (mul_mem_mul hg ?_) (hs ▸ inv_mem_inv hg))
  have hk : (H^6)⁻¹=H^6 := by rw [← inv_pow,hs]
  exact hk ▸ inv_mem_inv ha

/-- A symmetric finite subset of real affine maps of bounded 15-fold growth either has
only boundedly many slopes, or the maps in it all fix one point. -/
theorem finite_slopes_or_fixed (hgrid : HasGridBound) {K : ℕ} (hK : 0<K) (H : Finset Aff)
    (h1 : (1:Aff)∈H) (hs : H⁻¹=H) (hg : (H^15).card ≤ K*H.card) :
    (H.image slope).card ≤ 4*((2*(2*K))*(8*(2*K))^2) + 8*K+1 ∨ ∃ c : ℝ, ∀ f∈H, act f c=c := by
  classical
  by_cases hab : ∀ f∈H, ∀ g∈H, f*g=g*f
  · rcases abelian_of_comm H hab with h|h
    · left
      have hsub : H.image slope ⊆ {1} := by
        intro r hr; obtain ⟨f,hf,rfl⟩ := mem_image.mp hr; simpa using h f hf
      exact (card_le_card hsub).trans (by simp)
    · exact Or.inr h
  · push_neg at hab
    obtain ⟨f,hf,g,hg',hne⟩ := hab
    obtain ⟨u,hu,hu'⟩ := noncomm_trans H hs hf hg' hne
    let T := transSet (H^6)
    let R := H.image slope
    have hr : 0 < R.card := card_pos.mpr ⟨_, mem_image_of_mem slope h1⟩
    have upper : (transSet (H^14)).card ≤ K*T.card := by
      apply Nat.le_of_mul_le_mul_left (c:=R.card) _ hr
      calc
        _ ≤ _ := trans_upper H 14
        _ ≤ K*H.card := hg
        _ ≤ K*(R.card*T.card) := Nat.mul_le_mul_left K (trans_lower H h1 hs)
        _ = _ := by ring
    left
    by_cases hwidth : 8*K ≤ T.card
    · exact (few_scalars hgrid T R hK hwidth (fun r hr => (card_le_card (off_trans_sub H hs hr)).trans upper)).trans (by omega)
    · exact (many_conj H hs hu hu').trans (by change T.card ≤ _; omega)

end Aff
end
end Erdos101.Group14

/-! Rich affine maps over the reals have a positive-density subfamily in a pencil. -/
namespace Erdos101.Group14
open Finset
open scoped Pointwise BigOperators
noncomputable section

namespace Aff

def hits (A B : Finset ℝ) (f : Aff) := A.filter (fun x => f.act x ∈ B)

def targets (A B : Finset ℝ) (f : Aff) := (hits A B f).image f.act

lemma targets_sub (A B : Finset ℝ) (f : Aff) : targets A B f ⊆ B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hx).2

lemma card_targets (A B : Finset ℝ) (f : Aff) : (targets A B f).card=(hits A B f).card := card_image_of_injective _ (act_inj f)

def overlap (A B : Finset ℝ) (f g : Aff) := targets A B f ∩ targets A B g

def goodPairs (A B : Finset ℝ) (F : Finset Aff) (K n : ℕ) := (F ×ˢ F).filter (fun p => n ≤ 2*K^2*(overlap A B p.1 p.2).card)

lemma overlaps_cs (A B : Finset ℝ) (F : Finset Aff) :
    (∑ f∈F, (hits A B f).card)^2 ≤ B.card * ∑ p ∈ F×ˢF, (overlap A B p.1 p.2).card := by
  classical
  let d := fun y => (F.filter fun f => y ∈ targets A B f).card
  have hh (f:Aff) : (hits A B f).card = (B.filter fun y => y∈targets A B f).card := by
    rw [← card_targets]; congr 1; ext y; simp [and_iff_right_of_imp (fun hy => targets_sub A B f hy)]
  have hs : (∑ f∈F, (hits A B f).card)=∑ y∈B, d y := by
    simp only [hh, card_filter, d]; exact sum_comm
  have ho (p : Aff×Aff) : overlap A B p.1 p.2 = B.filter fun y => y∈targets A B p.1 ∧ y∈targets A B p.2 := by
    ext y; simp [overlap]; exact fun h _ => targets_sub A B p.1 h
  have hd : (∑ p ∈ F×ˢF, (overlap A B p.1 p.2).card) = ∑ y∈B, (d y)^2 := by
    simp only [ho, card_filter]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro y hy
    let S := F.filter fun f => y∈ targets A B f
    change _ = S.card^2
    rw [sq,← card_product, ← card_filter]
    congr 1; ext p; simp [S]; tauto
  rw [hs, hd]
  simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) B 1 d

lemma pairs_dense {n K : ℕ} (hn : 0<n) (A B : Finset ℝ) (F : Finset Aff)
    (hb : B.card≤n) (hf : ∀ f∈F, n≤K*(hits A B f).card) :
    F.card^2 ≤ 2*K^2*(goodPairs A B F K n).card := by
  classical
  let P := F×ˢF
  let hO := fun p : Aff×Aff => (overlap A B p.1 p.2).card
  let Gd := goodPairs A B F K n
  have hs := sum_le_sum hf
  simp only [sum_const, Nat.nsmul_eq_mul, ← mul_sum] at hs
  have hcs := overlaps_cs A B F
  have hEl : n*F.card^2 ≤ K^2 * ∑ p∈P, hO p := by
    apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
    calc
      _ = (F.card*n)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hs 2
      _ = K^2*(∑ f∈F, (hits A B f).card)^2 := by rw [mul_pow]
      _ ≤ K^2*(B.card * ∑ p∈P, hO p) := Nat.mul_le_mul_left _ hcs
      _ ≤ K^2*(n*∑ p∈P,hO p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
      _ = _ := by ring
  have ho_le (p : Aff×Aff) : hO p ≤ n := (card_le_card (inter_subset_left.trans (targets_sub A B p.1))).trans hb
  have ht (p) (hp : p∈P) : 2*K^2*hO p ≤ n + (if p∈Gd then 2*K^2*n else 0) := by
    by_cases hg : p∈Gd
    · simpa only [hg,if_true] using le_add_of_le_right (Nat.mul_le_mul_left _ (ho_le p))
    · simp only [hg,if_false,add_zero]
      exact le_of_lt <| lt_of_not_ge fun h => hg (mem_filter.mpr ⟨hp, h⟩)
  have htSum := sum_le_sum ht
  have hfil : (P.filter fun p => p∈Gd)=Gd := by ext p; simp [P,Gd,goodPairs]
  have hs' : (∑ p∈P, if p∈Gd then 2*K^2*n else 0)= Gd.card*(2*K^2*n) := by rw [← sum_filter]; simp [hfil]
  simp only [← mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at htSum
  rw [hs',show P.card=F.card*F.card from card_product _ _] at htSum
  apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
  change F.card^2*n ≤ 2*K^2*Gd.card*n
  nlinarith

lemma overlaps_le_quot (A B : Finset ℝ) (f g : Aff) :
    (overlap A B f g).card ≤ (hits A A (f⁻¹*g)).card := by
  classical
  apply card_le_card_of_injOn (act g⁻¹)
  · intro y hy
    obtain ⟨hf,hg⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨z,hz,he⟩ := mem_image.mp hf
    rw [← act_mul, inv_mul_cancel, act_one]
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hx).1, ?_⟩
    rw [act_mul, ← he, ← act_mul, inv_mul_cancel, act_one]
    exact (mem_filter.mp hz).1
  · exact (act_inj _).injOn

/-- Convenient hypothesis for a 4-path noncommutative graph-BSG bound. -/
def HasGraphBSG : Prop := ∀ K : ℕ, 0<K → ∃ C : ℕ, 0<C ∧ ∀ {n : ℕ}, 0<n →
    ∀ F T : Finset Aff, F.card ≤ n → T.card ≤ n →
      n^2 ≤ K*((F×ˢF).filter fun p => p.1⁻¹*p.2∈T).card →
      ∃ S ⊆ F, n ≤ C*S.card ∧ (S⁻¹*S).card ≤ C*n

private def coords (f:Aff) := (f.slope,f.shift)
private lemma coords_inj : Function.Injective coords := fun x y h => Aff.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem rich_pencil (hgb : HasGridBound) (hBSG : HasGraphBSG) (K : ℕ) (hK : 0<K) :
    ∃ C N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ (A B : Finset ℝ) (F : Finset Aff),
      A.card ≤ n → B.card ≤ n → F.card ≤ n → n ≤ K*F.card →
      (∀ f∈F, n ≤ K*(hits A B f).card) →
        (∃ r : ℝ, n ≤ C*(F.filter (fun f => f.slope=r)).card) ∨
        (∃ x y : ℝ, n ≤ C*(F.filter (fun f => f.act x=y)).card) := by
  classical
  let k := 2*K^2
  let L := 2*((2*k)*(8*k)^2)
  let Kg := L^2*(K^2*k)
  have hk : 0<k := by dsimp [k]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨Cg,hCg,hgrp⟩ := hBSG Kg (by dsimp [Kg]; positivity)
  let D := Cg^2
  let Q := (2*D*D)^15*D*(2*D)
  let R := 4*((2*(2*Q))*(8*(2*Q))^2)+8*Q+1
  let C := Cg*(2*D)^2*R
  have hD : 0<D := by dsimp [D]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hR : 0<R := Nat.succ_pos _
  refine ⟨C,4*k,?_⟩
  intro n hn A B F ha hb hfc hfl hfr
  have hn' : 0<n := by omega
  let good := goodPairs A B F K n
  let qf := fun p : Aff×Aff => p.1⁻¹*p.2
  let T := good.image qf
  have hT (g) (hg:g∈T) : n≤k*(hits A A g).card := by
    obtain ⟨⟨f,h⟩,hp,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hp).2.trans (Nat.mul_le_mul_left _ (overlaps_le_quot A B f h))
  have hTcard : T.card ≤ L*n := by
    rw [← card_image_of_injective T coords_inj]
    apply hgb (K:=k) hk hn ha ha
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    exact hT g hg
  let m := L*n
  have hnm : n ≤ m := Nat.le_mul_of_pos_left n hL
  have hden : m^2 ≤ Kg*((F×ˢF).filter fun p => qf p∈T).card := by
    have hsub : good ⊆ (F×ˢF).filter fun p => qf p∈T := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,mem_image_of_mem _ hp⟩
    have hG := (pairs_dense hn' A B F hb hfr).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
    calc
      m^2 = L^2*n^2 := by dsimp [m]; ring
      _ ≤ L^2*(K*F.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfl 2)
      _ = L^2*(K^2*F.card^2) := by ring
      _ ≤ L^2*(K^2*(k*((F×ˢF).filter fun p => qf p∈T).card)) := by gcongr
      _ = _ := by dsimp [Kg]; ring
  obtain ⟨S,hSF,hsz,hsq⟩ := hgrp (hn'.trans_le hnm) F T (hfc.trans hnm) hTcard hden
  have hSne : S.Nonempty := card_pos.mp <| Nat.pos_of_mul_pos_left (hn'.trans_le (hnm.trans hsz))
  have hquot : (S⁻¹*S).card ≤ D*S.card := hsq.trans ((Nat.mul_le_mul_left Cg hsz).trans (by dsimp [D]; ring_nf; rfl))
  let H := core S D
  have hHlarge := core_large S hSne hquot
  have hpow : (H^15).card ≤ Q*H.card := by
    calc
      _ ≤ _ := core_pow S hSne hquot 15
      _ ≤ (2*D*D)^15*D*(2*D*H.card) := Nat.mul_le_mul_left _ hHlarge
      _ = _ := by dsimp [Q]; ring
  obtain ⟨b,hbS,hbsize⟩ := core_intersection S hSne hquot
  let U := H.filter fun f => f*b∈S
  have hlo : n ≤ Cg*(2*D)^2 * U.card := (hnm.trans hsz).trans ((Nat.mul_le_mul_left Cg hbsize).trans (by dsimp [U,H]; ring_nf; rfl))
  rcases finite_slopes_or_fixed hgb hQ H (one_core S hSne hD) (inv_core S D) hpow with hs | hfix
  · left
    have hbigr : ∃ r∈H.image slope, U.card ≤ R*(U.filter fun f => f.slope=r).card := by
      by_contra! hno
      have hRne : (H.image slope).Nonempty := ⟨_,mem_image_of_mem slope (one_core S hSne hD)⟩
      have hSum := sum_lt_sum_of_nonempty hRne hno
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, sum_const, Nat.nsmul_eq_mul] at hSum
      · have := Nat.mul_le_mul_right U.card hs
        change _ ≤ R*U.card at this
        omega
      · intro f hf; exact mem_image_of_mem slope (mem_filter.mp hf).1
    obtain ⟨r,hr,hrsize⟩ := hbigr
    refine ⟨r*b.slope, hlo.trans ?_⟩
    have hh : (U.filter fun f => f.slope=r).card ≤ (F.filter fun f => f.slope=r*b.slope).card := by
      apply card_le_card_of_injOn (·*b)
      · intro f hf
        obtain ⟨hu,he⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨hSF (mem_filter.mp hu).2, by simp [he]⟩
      · exact (mul_left_injective b).injOn
    calc
      _ ≤ (Cg*(2*D)^2)*(R*(F.filter fun f => f.slope=r*b.slope).card) := Nat.mul_le_mul_left _ (hrsize.trans (Nat.mul_le_mul_left _ hh))
      _ = _ := by dsimp [C]; ring
  · right
    obtain ⟨p,hp⟩ := hfix
    refine ⟨b⁻¹.act p, p,hlo.trans ?_⟩
    have hh : U.card ≤ (F.filter fun f => f.act (b⁻¹.act p)=p).card := by
      apply card_le_card_of_injOn (·*b)
      · intro f hf
        have h := mem_filter.mp hf
        exact mem_filter.mpr ⟨hSF h.2, by rw [act_mul,←act_mul b b⁻¹,mul_inv_cancel,act_one,hp _ h.1]⟩
      · exact (mul_left_injective b).injOn
    calc
      _ ≤ Cg*(2*D)^2*(F.filter fun f => f.act (b⁻¹.act p)=p).card := Nat.mul_le_mul_left _ hh
      _ ≤ (Cg*(2*D)^2*(F.filter fun f => f.act (b⁻¹.act p)=p).card)*R := Nat.le_mul_of_pos_right _ hR
      _ = _ := by dsimp [C]; ring
end Aff
end
end Erdos101.Group14

/-! Four-path graph Balog–Szemerédi for restricted quotients in an arbitrary group.
Graph extraction adapted from Erdos101.AffineRatios16 (prover-16). -/
namespace Erdos101.Group14
open Finset
open scoped Pointwise BigOperators
noncomputable section
private theorem star_regular {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : Finset (α × α)) (N : β → Finset α) (n D : ℕ)
    (hn : 0 < n) (hD : 0 < D) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hP : P ⊆ A ×ˢ A) (hN : ∀ b ∈ B, N b ⊆ A) (hE : n^2 ≤ D * ∑ b ∈ B, (N b).card)
    (hbad : ∀ z ∈ P, (128*D^3)*(B.filter fun b => z.1 ∈ N b ∧ z.2 ∈ N b).card ≤ n) :
    ∃ b ∈ B, n ≤ 2*D*(N b).card ∧
      16*(P.filter fun p => p.1 ∈ N b ∧ p.2 ∈ N b).card ≤ (N b).card^2 := by
  classical
  let t (b : β) := (N b).card
  let bad (b : β) := (P.filter fun p => p.1 ∈ N b ∧ p.2 ∈ N b).card
  let H := B.filter fun b => n ≤ 2*D*t b
  let J := B.filter fun b => ¬n ≤ 2*D*t b
  have hsum : ∑ b∈H,t b + ∑ b∈J,t b=∑ b∈B,t b := sum_filter_add_sum_filter_not B _ t
  have hlow : 2*D*∑ b∈J,t b ≤ n^2 := calc
    _ = ∑ b∈J, 2*D*t b := mul_sum _ _ _
    _ ≤ J.card*n := J.sum_le_card_nsmul _ _ (fun b hb => (lt_of_not_ge (mem_filter.mp hb).2).le)
    _ ≤ _ := by rw [sq]; gcongr; exact (card_filter_le ..).trans hB
  have hall : n^2 ≤ D*∑ b∈B,t b := hE
  have hhigh : n^2 ≤ 2*D*∑ b∈H,t b := by rw [← hsum] at hall; nlinarith
  have hH1 : n ≤ 2*D*H.card := by
    apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
    calc
      n*n = n^2 := (sq _).symm
      _ ≤ _ := hhigh
      _ ≤ 2*D*(H.card*n) := Nat.mul_le_mul_left _ (H.sum_le_card_nsmul _ _ (fun b hb => (card_le_card (hN b (mem_filter.mp hb).1)).trans hA))
      _ = _ := by ring
  have hH : H.Nonempty := card_pos.mp (by by_contra! he; simp [show H.card=0 by omega] at hH1; omega)
  have hsumBad : 128*D^3*∑ b∈B,bad b ≤ n^3 := calc
    _ = (128*D^3)*∑ p∈P, (B.filter fun b => p.1∈N b ∧ p.2∈N b).card := by
      congr 1
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun b (p:α×α) => p.1∈N b ∧ p.2∈N b
    _ ≤ P.card*n := by rw [mul_sum]; exact P.sum_le_card_nsmul _ _ hbad
    _ ≤ (A.card*A.card)*n := by gcongr; exact (card_le_card hP).trans (card_product ..).le
    _ ≤ n*n*n := by gcongr
    _ = _ := by ring
  by_contra! hnone
  have hclaim (b) (hb:b∈H) : n^2 < 64*D^2*bad b := by
    obtain ⟨hb,hn'⟩ := mem_filter.mp hb
    have hu : t b^2 < 16*bad b := hnone b hb hn'
    calc
      _ ≤ (2*D*t b)^2 := Nat.pow_le_pow_left hn' _
      _ = (4*D^2)*t b^2 := by ring
      _ < (4*D^2)*(16*bad b) := by gcongr
      _ = _ := by ring
  have hass : H.card*n^2 < (64*D^2)*∑ b∈B,bad b := calc
    _ = ∑ _b∈H,n^2 := by simp
    _ < ∑ b∈H,64*D^2*bad b := sum_lt_sum_of_nonempty hH hclaim
    _ ≤ ∑ b∈B,64*D^2*bad b := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := (mul_sum ..).symm
  have hc : n^3 < n^3 := calc
    n^3 = n*n^2 := by ring
    _ ≤ (2*D*H.card)*n^2 := by gcongr
    _ = (2*D)*(H.card*n^2) := by ring
    _ < (2*D)*(64*D^2*∑ b∈B,bad b) := by gcongr
    _ = _ := by ring
    _ ≤ _ := hsumBad
  exact hc.false

/-- Restricted-quotient graph BSG for arbitrary groups. -/
theorem small_quot_of_restricted {G : Type} [Group G] [DecidableEq G]
    (A B T : Finset G) (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (hA : A.card≤n) (hB : B.card≤n) (hT : T.card≤n)
    (hE : n^2 ≤ D*((A×ˢB).filter fun p => p.1⁻¹*p.2∈T).card) :
    ∃ S ⊆ A, n ≤ 4*D*S.card ∧ (S⁻¹*S).card ≤ (4*D*(128*D^3)^2)*n := by
  classical
  let L := 128*D^3
  let N (b:G) := A.filter fun a => a⁻¹*b∈T
  let common (u v:G) := B.filter fun b => u∈N b ∧ v∈N b
  let P := (A×ˢA).filter fun p => L*(common p.1 p.2).card < n
  have hsum : n^2 ≤ D*∑ b∈B,(N b).card := hE.trans (le_of_eq (congrArg (D*·) (by
    simp only [card_filter,sum_product,N]; exact sum_comm)))
  obtain ⟨b0,hb0,hsize,hbad⟩ := star_regular A B P N n D hn hD hA hB
    (filter_subset ..) (fun b _ => filter_subset ..) hsum (fun z hz => (mem_filter.mp hz).2.le)
  let U := N b0
  let bad (u:G) := U.filter fun a => (u,a)∈P
  have hUA : U⊆A := filter_subset ..
  have hUne : 0<U.card := by by_contra! h; have he : (N b0).card=0 := by change U.card=0; omega
                             rw [he,mul_zero] at hsize; omega
  have hbad' : 16*(∑ u∈U,(bad u).card) ≤ U.card^2 := by
    have he : (P.filter fun z => z.1∈N b0 ∧ z.2∈N b0)=(U×ˢU).filter (·∈P) := by
      ext z; simp only [mem_filter,mem_product,U]; tauto
    simpa only [he,card_filter,sum_product,U,bad] using hbad
  let S := U.filter fun u => 4*(bad u).card ≤ U.card
  let J := U.filter fun u => ¬4*(bad u).card ≤ U.card
  have hsj : S.card+J.card=U.card := card_filter_add_card_filter_not _
  have hj : J.card*U.card ≤ 4*∑ u∈U,(bad u).card := calc
    _ ≤ ∑ u∈J,4*(bad u).card := J.card_nsmul_le_sum _ _ (fun u hu => (lt_of_not_ge (mem_filter.mp hu).2).le)
    _ ≤ ∑ u∈U,4*(bad u).card := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := (mul_sum ..).symm
  have hj' : 2*J.card≤U.card := by apply Nat.le_of_mul_le_mul_right _ hUne; nlinarith
  have hs : U.card≤2*S.card := by omega
  have hsz : n ≤ 4*D*S.card := hsize.trans ((Nat.mul_le_mul_left _ hs).trans (by ring_nf; rfl))
  refine ⟨S,fun u hu => hUA (mem_filter.mp hu).1, hsz,?_⟩
  let Pool := T ×ˢ T ×ˢ T ×ˢ T
  let delta (p:G×G×G×G) := p.1*p.2.1⁻¹*p.2.2.1*p.2.2.2⁻¹
  let Q (d:G) := Pool.filter fun p => delta p=d
  have hrep (d : G) (hd:d∈S⁻¹*S) : n^3 ≤ 4*D*L^2*(Q d).card := by
    obtain ⟨ui,hui,v,hv,rfl⟩ := mem_mul.mp hd
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp hui
    let I := U \ (bad u ∪ bad v)
    have hbadSub : bad u ∪ bad v ⊆ U := union_subset (filter_subset ..) (filter_subset ..)
    have hI : U.card ≤ 2*I.card := by
      have hct : I.card+(bad u ∪ bad v).card = U.card := card_sdiff_add_card_eq_card hbadSub
      have hu' := (mem_filter.mp hu).2; have hv' := (mem_filter.mp hv).2
      have hUni := card_union_le (bad u) (bad v); omega
    have hIsz : n ≤ 4*D*I.card := hsize.trans ((Nat.mul_le_mul_left _ hI).trans (by ring_nf; rfl))
    have good {w a:G} (hw:w∈S) (ha:a∈U) (hwa:a∉bad w) : n ≤ L*(common w a).card := by
      by_contra! hh
      exact hwa (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_product.mpr ⟨hUA (mem_filter.mp hw).1,hUA ha⟩,hh⟩⟩)
    let Domain := I.sigma fun a => common u a ×ˢ common v a
    have hdom : I.card * n^2 ≤ L^2*Domain.card := calc
      _ = ∑ _a∈I,n^2 := by simp
      _ ≤ ∑ a∈I,L^2*(common u a ×ˢ common v a).card := by
        apply sum_le_sum; intro a ha
        obtain ⟨haU,hnot⟩ := mem_sdiff.mp ha
        calc
           _ ≤ (L*(common u a).card)*(L*(common v a).card) := by
             rw [sq]; exact Nat.mul_le_mul (good hu haU (fun hx => hnot (mem_union_left _ hx))) (good hv haU (fun hx => hnot (mem_union_right _ hx)))
           _ = _ := by rw [card_product]; ring
      _ = _ := by simp [Domain,mul_sum]
    let f (z : Σ _a : G,G×G) : G×G×G×G := (u⁻¹*z.2.1, z.1⁻¹*z.2.1, z.1⁻¹*z.2.2, v⁻¹*z.2.2)
    have hm : Set.MapsTo f (Domain : Set (Σ _a : G,G×G)) (Q (u⁻¹*v)) := by
      rintro ⟨a,⟨b1,b2⟩⟩ hz
      obtain ⟨hb1,hb2⟩ := mem_product.mp (mem_sigma.mp hz).2
      obtain ⟨hu1,ha1⟩ := (mem_filter.mp hb1).2
      obtain ⟨hv2,ha2⟩ := (mem_filter.mp hb2).2
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨(mem_filter.mp hu1).2,mem_product.mpr ⟨(mem_filter.mp ha1).2,mem_product.mpr ⟨(mem_filter.mp ha2).2,(mem_filter.mp hv2).2⟩⟩⟩,?_⟩
      dsimp [delta,f]; group
    have hfi : Function.Injective f := by
      rintro ⟨a,b1,b2⟩ ⟨a',b1',b2'⟩ hh
      simp only [f,Prod.mk.injEq] at hh
      have he1 := mul_left_cancel hh.1; subst b1'
      have he2 := mul_left_cancel hh.2.2.2; subst b2'
      obtain rfl := inv_injective (mul_right_cancel hh.2.1)
      rfl
    have hcod := card_le_card_of_injOn f hm hfi.injOn
    calc
      _ = n*n^2 := by ring
      _ ≤ (4*D*I.card)*n^2 := Nat.mul_le_mul_right _ hIsz
      _ = 4*D*(I.card*n^2) := by ring
      _ ≤ 4*D*(L^2*Domain.card) := Nat.mul_le_mul_left _ hdom
      _ ≤ 4*D*(L^2*(Q (u⁻¹*v)).card) := by gcongr
      _ = _ := by ring
  have htot := sum_le_sum hrep
  simp only [sum_const,Nat.nsmul_eq_mul, ← mul_sum, Q,sum_card_fiberwise_eq_card_filter] at htot
  apply Nat.le_of_mul_le_mul_right (c:=n^3) _ (pow_pos hn _)
  calc
    _ ≤ _ := htot
    _ ≤ 4*D*L^2*Pool.card := Nat.mul_le_mul_left _ (card_filter_le _ _)
    _ = 4*D*L^2*T.card^4 := by simp only [Pool,card_product]; ring
    _ ≤ 4*D*L^2*n^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT 4)
    _ = _ := by dsimp [L]; ring

lemma Aff.graphBSG : Aff.HasGraphBSG := by
  intro K hK
  let C := 4*K*(128*K^3)^2 + 4*K
  refine ⟨C,by dsimp [C]; positivity, ?_⟩
  intro n hn F T hF hT hE
  obtain ⟨S,hSF,hS,hsq⟩ := small_quot_of_restricted F F T n K hn hK hF hF hT hE
  exact ⟨S,hSF,hS.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)), hsq.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))⟩

end
end Erdos101.Group14

namespace Erdos101.Group14.Aff
open Finset
private theorem gridBound : HasGridBound := @RichGrid25.rich_bound

/-- Positive-fraction parallelism or concurrence among real lines rich on a Cartesian grid. -/
theorem rich_pencil_unconditional (K : ℕ) (hK : 0<K) :
    ∃ C N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ (A B : Finset ℝ) (F : Finset Aff),
      A.card ≤ n → B.card ≤ n → F.card ≤ n → n ≤ K*F.card →
      (∀ f∈F, n ≤ K*(hits A B f).card) →
        (∃ r : ℝ, n ≤ C*(F.filter (fun f => f.slope=r)).card) ∨
        (∃ x y : ℝ, n ≤ C*(F.filter (fun f => f.act x=y)).card) :=
  rich_pencil gridBound graphBSG K hK

#print axioms rich_pencil_unconditional
end Erdos101.Group14.Aff
