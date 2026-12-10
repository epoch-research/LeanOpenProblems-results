import FormalConjecturesUtil
import Submission.Proof.SplitPhysical10

/-! # Genuinely exceptional Selberg pairs in natural dyadic rectangles

The index `g,i,j` records the gcd and the dyadic cells of the *reduced*
arms. `edges` is the pullback of the true pair population, not a product
of marginal exceptional sets. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

abbrev Pair := ℕ × ℕ
abbrev Key := ℕ × ℕ × ℕ

def gr (x : Pair) : ℕ := x.1.gcd x.2
def parts (x : Pair) : Pair := (x.1 / gr x, x.2 / gr x)
def lift (g : ℕ) (x : Pair) : Pair := (g*x.1,g*x.2)
def key (x : Pair) : Key := (gr x, Nat.log 2 (parts x).1, Nat.log 2 (parts x).2)
def box (B : Finset Pair) (t : Key) : Finset Pair := B.filter (fun x => key x = t)
def edges (B : Finset Pair) (t : Key) : Finset Pair := (box B t).image parts

def inds (R J : ℕ) : Finset ℕ := Icc (Nat.log 2 R - J) (Nat.log 2 R)
def arm (P : ℕ → Prop) (i : ℕ) : Finset ℕ := (Ico (2^i) (2*2^i)).filter P

def Hereditary (P : ℕ → Prop) : Prop := ∀ d, P d → ∀ a, a ∣ d → P a

/-- `g`, left and right reduction multiply back to both arguments exactly. -/
lemma recover (x : Pair) : lift (gr x) (parts x) = x := by
  exact Prod.ext ((mul_comm ..).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)))
    ((mul_comm ..).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)))

lemma rec1 (x : Pair) : gr x*(parts x).1 = x.1 := congrArg Prod.fst (recover x)
lemma rec2 (x : Pair) : gr x*(parts x).2 = x.2 := congrArg Prod.snd (recover x)
lemma coprime_parts {x : Pair} (h : 0<gr x) : (parts x).1.Coprime (parts x).2 := Nat.coprime_div_gcd_div_gcd h

lemma lcm_eq {x : Pair} (h : 0<gr x) : x.1.lcm x.2 = gr x*(parts x).1*(parts x).2 := by
  apply Nat.eq_of_mul_eq_mul_left h
  calc
    _ = x.1*x.2 := Nat.gcd_mul_lcm ..
    _ = (gr x*(parts x).1)*(gr x*(parts x).2) := congrArg₂ (·*·) (rec1 x).symm (rec2 x).symm
    _ = _ := by ring

lemma mem_box {x B t} : x∈box B t ↔ x∈B ∧ key x = t := mem_filter

lemma edge_lift {u B t} (hu : u∈edges B t) : lift t.1 u ∈ box B t ∧ parts (lift t.1 u) = u := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have h := (mem_box.mp hx).2
  have hg : gr x = t.1 := congrArg Prod.fst h
  rw [←hg,recover]; exact ⟨hx,rfl⟩

lemma card_edges (B : Finset Pair) (t : Key) : (edges B t).card = (box B t).card := by
  apply card_image_of_injOn
  intro x hx y hy heq
  have hg : gr x = gr y := congrArg Prod.fst (((mem_box.mp hx).2).trans ((mem_box.mp hy).2).symm)
  rw [←recover x,←recover y, hg, heq]

lemma log_shift {n : ℕ} (hn : 0<n) (J : ℕ) : Nat.log 2 (2^J*n) = Nat.log 2 n + J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ,show 2^J*2*n = (2^J*n)*2 by ring, Nat.log_mul_base (by decide) (by positivity),ih]; omega

lemma card_inds (R J : ℕ) : (inds R J).card ≤ J+1 := by rw [inds,Nat.card_Icc]; omega

lemma loc {R J i : ℕ} (hi : i∈inds R J) : 2^i ≤ 2^(Nat.log 2 R) ∧ R < (2^J*2)*2^i := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact ⟨Nat.pow_le_pow_right (by decide) h2, (Nat.lt_pow_succ_log_self (by decide : 1<2) R).trans_le (by
    rw [←pow_succ,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- True pairs in the compact cofactor window, including arbitrary
sparsity, extra congruence/squarefree conditions, and arbitrary truncation. -/
structure Window (B : Finset Pair) (R J : ℕ) (P : ℕ → Prop) : Prop where
  left : ∀ x∈B, 0<x.1 ∧ x.1 ≤ R ∧ P x.1
  right : ∀ x∈B, 0<x.2 ∧ x.2 ≤ R ∧ P x.2
  near : ∀ x∈B, R^2 ≤ 2^J*(x.1.lcm x.2)

lemma Window.compact {B R J P} (H : Window B R J P) {x} (hx : x ∈ B) :
    0<gr x ∧ gr x ≤ 2^J ∧ 0<(parts x).1 ∧ (parts x).1 ≤ R ∧ R ≤ 2^J*(parts x).1 ∧
    0<(parts x).2 ∧ (parts x).2 ≤ R ∧ R ≤ 2^J*(parts x).2 := by
  obtain ⟨hd,hd',_⟩ := H.left _ hx; obtain ⟨he,he',_⟩ := H.right _ hx
  have hr := hd.trans_le hd'
  have hg : 0<gr x := Nat.gcd_pos_of_pos_left _ hd
  have hn := H.near _ hx
  rw [pow_two,lcm_eq hg] at hn
  have ha : R ≤ 2^J*(parts x).1 := Nat.le_of_mul_le_mul_right (calc
    _ ≤ _ := hn
    _ = (2^J*(parts x).1)*(gr x*(parts x).2) := by ring
    _ ≤ (2^J*(parts x).1)*R := Nat.mul_le_mul_left _ ((rec2 x).le.trans he')) hr
  have hb : R ≤ 2^J*(parts x).2 := Nat.le_of_mul_le_mul_right (calc
    _ ≤ _ := hn
    _ = (2^J*(parts x).2)*(gr x*(parts x).1) := by ring
    _ ≤ (2^J*(parts x).2)*R := Nat.mul_le_mul_left _ ((rec1 x).le.trans hd')) hr
  have h₁ : 0<(parts x).1 := Nat.div_gcd_pos_of_pos_left _ hd
  have h₂ : 0<(parts x).2 := Nat.pos_of_ne_zero (fun ha => by have hh := rec2 x; rw [ha,mul_zero] at hh; omega)
  exact ⟨hg,Nat.le_of_mul_le_mul_right ((rec1 x).le.trans (hd'.trans ha)) h₁,
    h₁,(Nat.div_le_self ..).trans hd',ha,h₂,(Nat.div_le_self ..).trans he',hb⟩

lemma mem_inds {a R J : ℕ} (ha : 0<a) (hR : a ≤ R) (h : R ≤ 2^J*a) : Nat.log 2 a ∈ inds R J := by
  refine mem_Icc.mpr ⟨?_,Nat.log_mono_right hR⟩
  have h' : Nat.log 2 R ≤ Nat.log 2 a + J := (Nat.log_mono_right h).trans_eq (log_shift ha _)
  omega

def gcds (J : ℕ) (P : ℕ → Prop) : Finset ℕ := (Icc 1 (2^J)).filter P

def keys (R J : ℕ) (P : ℕ → Prop) : Finset Key := gcds J P ×ˢ ((inds R J) ×ˢ (inds R J))

lemma Window.key_mem {B R J P} (H : Window B R J P) (hP : Hereditary P) {x} (hx : x∈B) : key x∈keys R J P := by
  obtain ⟨hg,hg',ha,ha',ha'',hb,hb',hb''⟩ := H.compact hx
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hg,hg'⟩,hP _ (H.left x hx).2.2 _ (Nat.gcd_dvd_left ..)⟩,
    mem_product.mpr ⟨mem_inds ha ha' ha'', mem_inds hb hb' hb''⟩⟩

lemma arm_mem {P : ℕ→Prop} {a : ℕ} (ha : 0<a) (hp : P a) : a∈arm P (Nat.log 2 a) := by
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self _ ha.ne',by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<2) a⟩,hp⟩

lemma Window.true_edges {B R J P} (H : Window B R J P) (hP : Hereditary P) (t : Key) :
    edges B t ⊆ arm P t.2.1 ×ˢ arm P t.2.2 := by
  intro u hu; obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨hb,rfl⟩ := mem_box.mp hx
  obtain ⟨_,_,ha,_,_,hb',_,_⟩ := H.compact hb
  exact mem_product.mpr ⟨arm_mem ha (hP _ (H.left x hb).2.2 _ ⟨gr x,(rec1 x).symm.trans (mul_comm ..)⟩),
    arm_mem hb' (hP _ (H.right x hb).2.2 _ ⟨gr x,(rec2 x).symm.trans (mul_comm ..)⟩)⟩

end Erdos970.Box21
