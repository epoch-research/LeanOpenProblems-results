import Submission.IntrinsicGain1

/-! DirectionEnd1 -/

namespace Erdos101.DirectionEnd1
open Finset Module Submodule NumberField IntrinsicGain1 AdelicSwitch1
noncomputable section
open scoped Classical
universe a e w k

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
abbrev Cap {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) : Prop :=
  ∀ p v : V, (S.filter fun x => ∃ t : ℝ, x = p + t • v).card ≤ 4
abbrev DirCap (D : Finset Space) : Prop :=
  ∀ l : Space →ₗ[ℝ] ℝ, l ≠ 0 → (D.filter fun d => l d = 0).card ≤ 4
abbrev DirAdj (D : Finset Space) (x y : Space) : Prop :=
  ∃ d ∈ D, ∃ t : ℝ, d ≠ 0 ∧ t ≠ 0 ∧ x-y=t • d
abbrev Spatial : Prop := ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ∀ X Y D : Finset Space,
  X.card ≤ n → Y.card ≤ n → D.card ≤ n → Cap X → Cap Y → DirCap D →
  k * ((X ×ˢ Y).filter fun xy => DirAdj D xy.1 xy.2).card < n^2

private abbrev hom (p : Plane) : Space := (p,1)

private lemma zero_slice (l : Space →ₗ[ℝ] ℝ) (hn : l ≠ 0) :
    ∃ o v : Plane, ∀ x : Plane, l (hom x) = 0 → ∃ r : ℝ, x = o + r • v := by
  let a := l ((1,0),0); let b := l ((0,1),0); let c := l ((0,0),1)
  have hx (x : Space) : l x = x.1.1 * a + x.1.2 * b + x.2 * c := by
    nth_rw 1 [show x = x.1.1 • (((1,0),0) : Space) + x.1.2 • (((0,1),0) : Space) + x.2 • (((0,0),1) : Space) by ext <;> simp]
    simp only [map_add,map_smul,smul_eq_mul,a,b,c]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by
        intro he; apply hn; apply LinearMap.ext; intro x; simp [hx,ha,hb,he]
      exact ⟨0,0,fun x h => False.elim (hc (by simpa [hx, hom,ha,hb] using h))⟩
    · refine ⟨(0,-c/b),(1,0),fun x h => ⟨x.1,?_⟩⟩
      rw [hx] at h; change x.1*a+x.2*b+1*c=0 at h
      apply Prod.ext <;> dsimp
      · ring
      · rw [mul_zero,add_zero]; apply (eq_div_iff hb).2; rw [ha,mul_zero,zero_add,one_mul] at h; linarith
  · refine ⟨(-c/a,0),(-b/a,1),fun x h => ⟨x.2,?_⟩⟩
    rw [hx] at h; change x.1*a+x.2*b+1*c=0 at h
    apply Prod.ext <;> dsimp
    · field_simp [ha]; linarith
    · ring

lemma dirCap (S : Finset Plane) (hc : Cap S) : DirCap (S.image hom) := by
  intro l hl; obtain ⟨o,v,h⟩ := zero_slice l hl
  refine (card_le_card_of_injOn Prod.fst (t:=S.filter fun x => ∃ r : ℝ, x=o+r • v) ?_ ?_).trans (hc o v)
  · intro x hx
    obtain ⟨hm,hzero⟩ := mem_filter.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨hp,h p hzero⟩
  · intro x hx y hy he
    obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨q,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact congrArg hom he

private lemma perp (x y : Space) : ∃ l : Space →ₗ[ℝ] ℝ, l ≠ 0 ∧ l x = 0 ∧ l y = 0 := by
  let s : Finset Space := {x,y}
  have h : (span ℝ (s : Set Space)) < ⊤ := by
    apply lt_top_of_finrank_lt_finrank
    apply (finrank_span_finset_le_card (R:=ℝ) s).trans_lt
    calc s.card ≤ 2 := Finset.card_insert_le .. |>.trans (by simp)
         _ < finrank ℝ Space := by simp [Space,Plane,Module.finrank_prod]
  obtain ⟨l,hl,he⟩ := exists_dual_map_eq_bot_of_lt_top h inferInstance
  have hz (z : Space) (h : z ∈ s) : l z = 0 := by
    apply (mem_bot ℝ).1; rw [←he]; exact mem_map_of_mem (subset_span h)
  exact ⟨l,hl,hz _ (by simp [s]),hz _ (by simp [s])⟩

private lemma scaled_inj {A : Type*} {p : A → Plane} (hp : Function.Injective p)
    (c : A → ℝ) (hc : ∀ i, c i ≠ 0) : Function.Injective fun i => c i • hom (p i) := by
  intro i j hij
  have he : c i = c j := by simpa [hom] using congrArg Prod.snd hij
  change c i • hom (p i) = c j • hom (p j) at hij
  rw [←he] at hij
  exact hp (congrArg Prod.fst ((smul_right_injective Space (hc i)) hij))

lemma scaled_cap {A : Type*} [Fintype A] (p : A → Plane) (hp : Function.Injective p)
    (c : A → ℝ) (hc : ∀ i, c i ≠ 0) (hP : Cap (univ.image p)) : Cap (univ.image fun i => c i • hom (p i)) := by
  intro o v; obtain ⟨l,hl,hlo,hlv⟩ := perp o v
  let D := (univ.image p).image hom
  let z (x : Space) : Space := hom (x.2⁻¹ • x.1)
  have hz (i : A) : z (c i • hom (p i)) = hom (p i) := by simp [z,hom,smul_smul,hc]
  refine (card_le_card_of_injOn z (t:=D.filter fun d => l d=0) ?_ ?_).trans (dirCap _ hP l hl)
  · intro x hx; obtain ⟨hm,r,hr⟩ := mem_filter.mp hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    rw [hz]; refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)),?_⟩
    have hh := congrArg l hr; simp only [map_smul,map_add,hlo,hlv,smul_eq_mul,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc i)
  · intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    rw [hz,hz] at he; rw [hp (congrArg Prod.fst he)]

structure Realizes {K W A E : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Fintype A] (Dg : Diagram K W A E) where
  embed : K →+* ℝ
  project : W →ₛₗ[embed] Space
  p : A → Plane
  inj : Function.Injective p
  layer : A → ℝ
  nz : ∀ i, layer i ≠ 0
  rep : ∀ i, project (Dg.point i) = layer i • hom (p i)
  cap : Cap (univ.image p)

variable {K W A E : Type*} [Field K] [AddCommGroup W] [Module K W] [Fintype A]

theorem realize_flat (Dg : Diagram K W A E) (R : Realizes Dg) (S : Finset E)
    (F G : A → K) (hF : ∀ i, F i ≠ 0) (hG : ∀ i, G i ≠ 0)
    (h : ∀ e ∈ S, Dg.g₂ e = F (Dg.row 0 e) * G (Dg.row 1 e)) :
    ∃ X Y D : Finset Space, X.card ≤ Fintype.card A ∧ Y.card ≤ Fintype.card A ∧ D.card ≤ Fintype.card A ∧
      Cap X ∧ Cap Y ∧ DirCap D ∧ S.card ≤ ((X ×ˢ Y).filter fun xy => DirAdj D xy.1 xy.2).card := by
  let c i := (R.embed (F i))⁻¹ * R.layer i
  let d i := R.embed (G i) * R.layer i
  let x i := c i • hom (R.p i)
  let y i := d i • hom (R.p i)
  let D := (univ.image R.p).image hom
  have hc i : c i ≠ 0 := mul_ne_zero (inv_ne_zero ((map_ne_zero R.embed).mpr (hF i))) (R.nz i)
  have hd i : d i ≠ 0 := mul_ne_zero ((map_ne_zero R.embed).mpr (hG i)) (R.nz i)
  have hi := scaled_inj R.inj c hc
  have hj := scaled_inj R.inj d hd
  let link (e : E) := (x (Dg.row 0 e),y (Dg.row 1 e))
  refine ⟨univ.image x,univ.image y,D,(card_image_le ..).trans_eq card_univ,(card_image_le ..).trans_eq card_univ,
    (card_image_le ..).trans ((card_image_le ..).trans_eq card_univ),scaled_cap _ R.inj c hc R.cap,
    scaled_cap _ R.inj d hd R.cap,dirCap _ R.cap,card_le_card_of_injOn link ?_ ?_⟩
  · intro e he
    let u := Dg.row 0 e; let v := Dg.row 1 e; let b := Dg.row 2 e
    have hlink : ∃ t : ℝ, t ≠ 0 ∧ x u - y v = t • hom (R.p b) := by
      obtain ⟨g,hg⟩ := Dg.rel₂ e
      have rel := congrArg R.project hg
      simp only [map_add,map_smulₛₗ,R.rep,h e he,map_mul,smul_smul] at rel
      have hz : R.embed (F u) ≠ 0 := (map_ne_zero R.embed).mpr (hF u)
      have heq : x u - y v = ((R.embed (F u))⁻¹ * (R.embed g * R.layer b)) • hom (R.p b) := by
        apply sub_eq_iff_eq_add.mpr
        calc x u = (R.embed (F u))⁻¹ • (R.layer u • hom (R.p u)) := (smul_smul ..).symm
             _ = ((R.embed (F u))⁻¹ * (R.embed g * R.layer b)) • hom (R.p b) + y v := by
               rw [show R.layer u • hom (R.p u) = ((R.embed (F u)*R.embed (G v))*R.layer v) • hom (R.p v) + (R.embed g*R.layer b) • hom (R.p b) from rel,smul_add,smul_smul,smul_smul,add_comm]; congr 2; field_simp [hz]; ring
      refine ⟨_,?_,heq⟩
      intro he; rw [he,zero_smul,sub_eq_zero] at heq
      have hey := congrArg (fun w : Space => w.2⁻¹ • w.1) heq
      have hu : u ≠ v := (Dg.sep e).ne (by decide : (0 : Fin 4) ≠ 1)
      exact hu (R.inj (by simpa [x,y,hom,smul_smul,hc,hd] using hey))
    obtain ⟨t,ht,hh⟩ := hlink
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ u),mem_image_of_mem _ (mem_univ v)⟩,
      hom (R.p b),mem_image_of_mem _ (mem_image_of_mem _ (mem_univ b)),t,?_,ht,hh⟩
    intro hzero; have := congrArg Prod.snd hzero; norm_num [hom] at this
  · intro e he r hr h'; apply Dg.pair 0 1 (by decide); exact Prod.ext (hi (congrArg Prod.fst h')) (hj (congrArg Prod.snd h'))

theorem sparse (sp : Spatial) (K : Type k) [Field K] [NumberField K]
    (P : Finset (FinitePlace K)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ N : ℕ, ∀ (W : Type w) (A : Type a) (E : Type e) [AddCommGroup W] [Module K W]
      [Fintype A] [Nonempty A], ∀ Dg : Diagram K W A E, Realizes Dg → ∀ S : Finset E,
      (∀ p : FinitePlace K, p ∉ P → ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        Dg.Square a b c d → p (Dg.hol a b c d) ≤ 1) →
      N ≤ Fintype.card A → (S.card : ℝ) < δ * (Fintype.card A : ℝ)^2 := by
  let z := Web.shrink^[P.card + Fintype.card (InfinitePlace K)] δ
  have hz : 0 < z := Web.retained_pos hd hd1 _
  obtain ⟨k,hk⟩ := exists_nat_gt (((Web.catalogue K).card : ℝ) / z^4)
  have hk' : ((Web.catalogue K).card : ℝ) ≤ z^4 * (k+1 : ℕ) := by
    apply le_of_lt; rw [mul_comm]; apply (div_lt_iff₀ (pow_pos hz _)).1
    exact hk.trans (by exact_mod_cast Nat.lt_succ_self k)
  obtain ⟨N,hN⟩ := sp (k+1) (Nat.succ_pos _)
  refine ⟨N,?_⟩
  intro W A E _ _ _ _ Dg R S hS hlarge
  by_contra! hdense
  obtain ⟨U,_,hm,F,G,hF,hG,hU⟩ := Dg.intrinsic_flat S P hS hd hd1 hdense
  obtain ⟨X,Y,D,hx,hy,hd',hcx,hcy,hcd,hcount⟩ := realize_flat Dg R U F G hF hG hU
  have hU' := (Nat.mul_le_mul_left (k+1) hcount).trans_lt (hN _ hlarge X Y D hx hy hd' hcx hcy hcd)
  have hx' : (k+1 : ℕ) * (U.card : ℝ) < (Fintype.card A : ℝ)^2 := by exact_mod_cast hU'
  have := (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg U.card))
  exact ((hm.trans this).not_gt (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hx' (pow_pos hz _)))

end
end Erdos101.DirectionEnd1
