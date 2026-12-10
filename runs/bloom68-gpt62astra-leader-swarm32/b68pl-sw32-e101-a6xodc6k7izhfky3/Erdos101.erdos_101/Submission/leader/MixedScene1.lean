import Submission.PairCapEnd1

/-! MixedScene1 -/
namespace Erdos101.MixedScene1
open Finset Module Submodule PairCapEnd1 DirectionEnd1 IntrinsicGain1
open scoped Classical
open Filter
noncomputable section
universe k w a e

variable {K W A E : Type*} [Field K] [AddCommGroup W] [Module K W]

structure Web (K W A E : Type*) [Field K] [AddCommGroup W] [Module K W] where
  q : A → W
  nz : ∀ a, q a ≠ 0
  apart : ∀ a b (s : K), q a = s • q b → a=b
  row : Fin 4 → E → A
  sep : ∀ e, Function.Injective fun i => row i e
  codeg : ∀ i j, i ≠ j → Function.Injective fun e => (row i e,row j e)
  line : ∀ e i j, i ≠ j → ∀ k, q (row k e) ∈ span K {q (row i e),q (row j e)}

namespace Web
variable (B : Web K W A E)

def Mixed (U : Submodule K W) (e : E) : Prop :=
  (∃ i, B.q (B.row i e) ∈ U) ∧ ∃ j, B.q (B.row j e) ∉ U

private lemma outside (U : Submodule K W) {e : E} (h : B.Mixed U e) {i : Fin 4}
    (hi : B.q (B.row i e) ∈ U) (j : Fin 4) (hj : j ≠ i) : B.q (B.row j e) ∉ U := by
  intro hq; obtain ⟨k,hk⟩ := h.2
  apply hk; apply SetLike.le_def.mp (span_le.mpr ?_ : span K {B.q (B.row i e), B.q (B.row j e)} ≤ U) (B.line e i j hj.symm k)
  intro x hx; rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact hi
  · rw [Set.mem_singleton_iff] at h; simpa [h] using hq

private lemma horizon [Infinite K] [Finite A] (q : A → W) (U : Submodule K W) :
    ∃ l : Dual K W, ∀ i, l (q i) = 0 ↔ q i ∈ U := by
  let J := {i : A // q i ∉ U}
  obtain ⟨m,hm⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun i : J => U.mkQ (q i.val))
    fun i => by simpa using i.2
  refine ⟨m.comp U.mkQ,fun i => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra h'; exact hm ⟨i,h'⟩ h
  · change m (Submodule.Quotient.mk (q i))=0; rw [(Submodule.Quotient.mk_eq_zero U).mpr h,map_zero]

private def u (i : Fin 4) : Fin 4 := if i=0 then 1 else 0
private def w (i : Fin 4) : Fin 4 := if i=2 then 1 else 2
private lemma picks : ∀ i, u i ≠ i ∧ w i ≠ i ∧ u i ≠ w i := by decide

private def dummy : Diagram K W A Empty := {
  point := B.q, nz := B.nz, apart := B.apart, row := fun _ e => e.elim,
  sep := fun e => e.elim, pair := fun _ _ _ e => e.elim,
  g₂ := Empty.elim, g₃ := Empty.elim, rel₂ := (fun e => nomatch e), rel₃ := (fun e => nomatch e),
  shape := 1, shape_eq := (fun e => nomatch e) }


theorem count_mixed [Fintype A] [Infinite K] (σ : K →+* ℝ) (hcap : PairCap K B.q) (U : Submodule K W) (S : Finset E) :
    ∃ X D : Finset Space, X.card ≤ Fintype.card A ∧ D.card ≤ Fintype.card A ∧ Cap X ∧ DirCap D ∧
      (S.filter (B.Mixed U)).card ≤ 4 * ((X ×ˢ X).filter fun xy => DirAdj D xy.1 xy.2).card := by
  obtain ⟨R⟩ := PairCapEnd1.realize σ B.dummy hcap
  obtain ⟨l,hl⟩ := horizon B.q U
  let t (i : A) := if l (B.q i) = 0 then 1 else (l (B.q i))⁻¹
  have ht (i : A) : t i ≠ 0 := by simp only [t]; split_ifs with h <;> simp [h]
  let c (i : A) := R.embed (t i) * R.layer i
  have hc (i : A) : c i ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (ht i)) (R.nz i)
  let x (i : A) : Space := c i • (R.p i,(1 : ℝ))
  let dir (p : Plane) : Space := (p,1)
  let D := (univ.image R.p).image dir
  let X := univ.image x
  have hi : Function.Injective x := by
    intro i j h; apply R.inj
    have := congrArg (fun z : Space => z.2⁻¹ • z.1) h
    simpa [x,smul_smul,hc] using this
  have rep (a : A) : R.project (B.q a) = R.layer a • dir (R.p a) := R.rep a
  let H := (X ×ˢ X).filter fun xy => DirAdj D xy.1 xy.2
  let tag (e : E) := if h : B.Mixed U e then h.1.choose else 0
  let link (e : E) := (x (B.row (u (tag e)) e),x (B.row (w (tag e)) e))
  have link_mem (e : E) (he : B.Mixed U e) : link e ∈ H := by
    let i := tag e; let b := B.row i e; let a := B.row (u i) e; let d := B.row (w i) e
    have hbi : B.q (B.row i e) ∈ U := by simpa only [i,tag,dif_pos he] using he.1.choose_spec
    have ha : l (B.q a) ≠ 0 := fun h => B.outside U he hbi _ (picks i).1 ((hl a).mp h)
    have hd : l (B.q d) ≠ 0 := fun h => B.outside U he hbi _ (picks i).2.1 ((hl d).mp h)
    obtain ⟨g,h,rel⟩ := mem_span_pair.mp (B.line e (w i) i (picks i).2.1 (u i))
    change g • B.q d + h • B.q b = B.q a at rel
    have hn : h ≠ 0 := by
      intro hz; rw [hz,zero_smul,add_zero] at rel
      exact (B.sep e).ne (picks i).2.2 (B.apart a d g rel.symm)
    have hlb : l (B.q b) = 0 := (hl b).mpr hbi
    have hr := congrArg l rel; simp only [map_smul,map_add,smul_eq_mul,hlb,mul_zero,add_zero] at hr
    have hg : t a * g = t d := by dsimp only [t]; rw [if_neg ha,if_neg hd]; field_simp [ha,hd]; linear_combination hr
    have rel' : t a • B.q a - t d • B.q d = (t a*h) • B.q b := by
      rw [←rel,smul_add,smul_smul,smul_smul,hg,add_sub_cancel_left]
    have hh := congrArg R.project rel'
    simp only [map_sub,map_smulₛₗ,rep,smul_smul] at hh
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ a),mem_image_of_mem _ (mem_univ d)⟩,
      dir (R.p b),mem_image_of_mem _ (mem_image_of_mem _ (mem_univ b)),R.embed (t a*h) * R.layer b,?_,?_,hh⟩
    · intro h; have := congrArg Prod.snd h; norm_num [dir] at this
    · exact mul_ne_zero ((map_ne_zero _).mpr (mul_ne_zero (ht a) hn)) (R.nz b)
  refine ⟨X,D,(card_image_le ..).trans_eq card_univ,(card_image_le ..).trans ((card_image_le ..).trans_eq card_univ),
    scaled_cap _ R.inj c hc R.cap,dirCap _ R.cap,?_⟩
  have hbound := card_le_card_of_injOn (s:=S.filter (B.Mixed U)) (t:=(univ : Finset (Fin 4)) ×ˢ H)
    (fun e => (tag e,link e)) (fun e he => mem_product.mpr ⟨mem_univ _,link_mem e (mem_filter.mp he).2⟩) (by
      intro e he f hf hh
      change (tag e,link e) = (tag f,link f) at hh
      have ht' := congrArg Prod.fst hh; change tag e = tag f at ht'
      have hxy := congrArg Prod.snd hh; change link e = link f at hxy; dsimp only [link] at hxy
      rw [←ht'] at hxy; apply B.codeg _ _ (picks (tag e)).2.2
      exact Prod.ext (hi (congrArg Prod.fst hxy)) (hi (congrArg Prod.snd hxy)))
  simpa only [card_product,card_univ,Fintype.card_fin,H] using hbound

theorem sparse (sp : Spatial) (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (K : Type k) (W : Type w) (A : Type a) (E : Type e)
    [Field K] [AddCommGroup W] [Module K W] [Fintype A] [Infinite K], ∀ (_σ : K →+* ℝ)
    (B : Web K W A E), PairCap K B.q → Fintype.card A ≤ n → ∀ U : Submodule K W, ∀ S : Finset E,
    k * (S.filter (B.Mixed U)).card < n^2 := by
  obtain ⟨N,hN⟩ := sp (k*4) (by positivity)
  refine ⟨N,?_⟩; intro n hn K W A E _ _ _ _ _ σ B hcap hcard U S
  obtain ⟨X,D,hx,hd,hcx,hcd,he⟩ := B.count_mixed σ hcap U S
  calc k * (S.filter (B.Mixed U)).card ≤ k*(4*((X ×ˢ X).filter fun xy => DirAdj D xy.1 xy.2).card) := Nat.mul_le_mul_left _ he
       _ = (k*4)*_ := (mul_assoc ..).symm
       _ < n^2 := hN n hn X X D (hx.trans hcard) (hx.trans hcard) (hd.trans hcard) hcx hcx hcd

def CapOn (C : Finset A) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (C.filter fun a => B.q a ∈ span K {B.q i,B.q j}).card ≤ 4

def Hit (C : Finset A) (e : E) : Prop := ∀ i, B.row i e ∈ C

private def restrict (C : Finset A) (T : Finset E) (hT : ∀ e∈T, B.Hit C e) : Web K W C T := {
  q := fun i => B.q i, nz := fun i => B.nz i,
  apart := fun _ _ t h => Subtype.ext (B.apart _ _ t h),
  row := fun i e => ⟨B.row i e, hT e e.2 i⟩,
  sep := fun e _ _ h => B.sep e (congrArg Subtype.val h),
  codeg := fun i j hij _ _ h => Subtype.ext (B.codeg i j hij (Prod.ext
    (congrArg (Subtype.val ∘ Prod.fst) h) (congrArg (Subtype.val ∘ Prod.snd) h))),
  line := fun e i j hij k => B.line e i j hij k }

theorem sparse_windows (sp : Spatial) (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (K : Type k) (W : Type w) (A : Type a) (E : Type e)
      [Field K] [AddCommGroup W] [Module K W] [Infinite K], ∀ (_σ : K →+* ℝ) (B : Web K W A E)
      (C : Finset A), B.CapOn C → C.card ≤ n → ∀ U : Submodule K W, ∀ S : Finset E,
      k * (S.filter (B.Mixed U)).card < n^2 + k * (S.filter fun e => ¬ B.Hit C e).card := by
  obtain ⟨N,hN⟩ := sparse sp k hk
  refine ⟨N,?_⟩; intro n hn K W A E _ _ _ _ σ B C hcap hcard U S
  let T := S.filter (B.Hit C)
  let B' := B.restrict C T fun _ he => (mem_filter.mp he).2
  have hc : PairCap K B'.q := by
    intro i j hij
    refine (card_le_card_of_injOn Subtype.val (t:=C.filter fun a => B.q a ∈ span K {B.q i,B.q j}) ?_ Subtype.val_injective.injOn).trans
      (hcap i i.2 j j.2 (fun he => hij (Subtype.ext he)))
    exact fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩
  have hz := hN n hn K W C T σ B' hc (by simpa using hcard) U univ
  change k*(T.attach.filter fun e : T => B.Mixed U e.val).card < n^2 at hz
  rw [Finset.filter_attach (B.Mixed U) T,card_map,card_attach] at hz
  let F := S.filter (B.Mixed U)
  have ht : (F.filter (B.Hit C)).card = (T.filter (B.Mixed U)).card := by simp only [F,T,filter_filter,and_comm]
  have hbad : (F.filter fun e => ¬ B.Hit C e).card ≤ (S.filter fun e => ¬ B.Hit C e).card := by
    apply card_le_card; exact fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  change k*F.card < _
  rw [← F.card_filter_add_card_filter_not (B.Hit C),mul_add,ht]
  exact Nat.add_lt_add_of_lt_of_le hz (Nat.mul_le_mul_left k hbad)

theorem uniform_mixed (sp : Spatial) [Infinite K] (σ : K →+* ℝ) (S : ℕ → Finset E)
    (hcat : ∀ l : ℕ, 0 < l → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      l*((S r).filter fun e => ¬ B.Hit C e).card ≤ r^2) (l : ℕ) (hl : 0 < l) :
    ∀ᶠ r in atTop, ∀ U : Submodule K W, l*((S r).filter (B.Mixed U)).card < r^2 := by
  obtain ⟨c,hc⟩ := hcat (2*l) (by positivity)
  let q := c+1
  have hq : 0 < q := Nat.succ_pos _
  obtain ⟨N,hN⟩ := sparse_windows sp (q^2*(2*l)) (by positivity)
  filter_upwards [hc,eventually_ge_atTop N] with r hC hr
  obtain ⟨C,hcap,hcard,hbad⟩ := hC
  have hnr : N ≤ q*r := hr.trans (Nat.le_mul_of_pos_left _ hq)
  have hsize : C.card ≤ q*r := hcard.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro U
  have hh := hN _ hnr K W A E σ B C hcap hsize U (S r)
  simp only [mul_pow,mul_assoc] at hh hbad; rw [←Nat.mul_add] at hh
  have hfinal := (Nat.lt_of_mul_lt_mul_left hh).trans_le (Nat.add_le_add_left hbad _)
  rw [←two_mul] at hfinal
  exact Nat.lt_of_mul_lt_mul_left hfinal

end Web
end
end Erdos101.MixedScene1
