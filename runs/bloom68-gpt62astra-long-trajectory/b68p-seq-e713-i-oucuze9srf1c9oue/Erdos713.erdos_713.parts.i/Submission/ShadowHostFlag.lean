import Submission.ShadowHostPlace

/-! The virtual flag uses the `u`-spoke. The two moving collision sets are
separately bounded by the uniqueness of a safe three-path at far ends. -/
namespace Shadow713.Host
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V}

def selected (G : SimpleGraph V) (p : V) (k t : ℝ) := poleTrace G p (irregular G k t) k t

theorem good_pair {k t : ℝ} {x : Fin 7 → Point G p} (hx : (selected G p k t).admissible x)
    {i j : Fin 7} (d : i ≠ j) : spoke G p (x i) ≠ spoke G p (x j) ∧ Far G (x i) (x j) ∧
    ((waste G (x i) (x j)).card : ℝ) ≤ t*k ∧ (1-t)*k ≤ ((raw G p).mult {x i,x j} : ℝ) := by
  have h := hx.2 i j d
  change ¬ (_ ∨ (_,_) ∈ irregular G k t ∨ _ < _) at h
  simp only [irregular,mem_filter,mem_univ,true_and,not_or,not_not,not_lt] at h
  exact ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩

theorem good_rad {k t : ℝ} {x : Fin 7 → Point G p} (hx : (selected G p k t).admissible x) :
    Injective (fun i ↦ spoke G p (x i)) := fun _ _ h ↦ by_contra fun hn ↦ (good_pair hx hn).1 h

theorem good_nonadj {k t : ℝ} {x : Fin 7 → Point G p} (hx : (selected G p k t).admissible x) (i j : Fin 7) :
    ¬G.Adj (x i).val (x j).val := by
  rcases eq_or_ne i j with rfl|d; exact fun h ↦ h.ne rfl; exact (good_pair hx d).2.1.2.1

theorem OpenLift.barrier {x : Fin 7 → V} (F : OpenLift G x) (free : J.Free G)
    {c : Fin 3 → V} (hc : Injective (Sum.elim F.label c))
    (hu : G.Adj (x 4) (c 1) ∧ G.Adj (c 0) (c 1)) (hv : G.Adj (x 5) (c 2) ∧ G.Adj (c 0) (c 2)) :
    Barrier G (c 0) (x 6) (univ.image (Sum.elim F.label c)) := by
  refine ⟨card_image_le.trans (by decide),?_⟩
  intro h z m P; by_contra! hn; apply free; apply F.complete c hc hu hv P
  intro i; have hh := mem_image_of_mem (Sum.elim F.label c) (mem_univ i)
  exact ⟨fun e ↦ hn.1 (e ▸ hh),fun e ↦ hn.2.1 (e ▸ hh),fun e ↦ hn.2.2 (e ▸ hh)⟩

theorem flag_rule (sqf : SquareFree G) (free : J.Free G) {x : Fin 7 → Point G p} (F : OpenLift G (Subtype.val ∘ x))
    (uv : Far G (x 4) (x 5)) (uw : Far G (x 4) (x 6)) (vw : Far G (x 5) (x 6)) :
    (raw G p).mult {x 4,x 5} ≤ (raw G p).mult {x 4,x 5,x 6} + (waste G (x 4) (x 6)).card + 197 := by
  let u := x 4; let v := x 5; let w := x 6; let T := raw G p
  let D := T.pool {u,v}; let W := waste G u w
  let fixed := univ.image F.label
  have hfixed : fixed.card ≤ 39 := card_image_le.trans (by decide)
  let h := spoke G u; let j := spoke G v
  have sub : D ⊆ centres G u v := pool_sub sqf (fun he ↦ uv.1 (congrArg Subtype.val he))
  have P (l : V) (hl : l ∈ D) : Channel G u (h l) l (j l) v := from_centre (sub hl)
  have hi : Set.InjOn h D := (first_inj sqf ..).mono sub
  have ji : Set.InjOn j D := (last_inj sqf ..).mono sub
  let C := D.filter fun l ↦ h l ∉ W
  have csub : C ⊆ D := filter_subset ..
  have usable {l} (hl : l ∈ C) : (∃ z ∈ centres G u w, spoke G u z = h l) ∧ (h l,w.val) ∉ marks G := by
    have adj := Support.mem_nb.mpr (P l (csub hl)).1.1
    have hn := (mem_filter.mp hl).2
    have hs : h l ∈ starts G u w := by by_contra hh; exact hn (mem_union_left _ (mem_sdiff.mpr ⟨adj,hh⟩))
    obtain ⟨z,hz,he⟩ := mem_image.mp hs
    exact ⟨⟨z,far_eq uw ▸ hz,he⟩,fun hm ↦ hn (mem_union_right _ (mem_filter.mpr ⟨adj,hm⟩))⟩
  let z (l : V) := if H : l ∈ C then (usable H).1.choose else l
  have zs {l} (hl : l ∈ C) : z l ∈ centres G u w ∧ spoke G u (z l) = h l := by simpa only [z,dif_pos hl] using (usable hl).1.choose_spec
  let m (l : V) := spoke G w (z l)
  have Q {l} (hl : l ∈ C) : Channel G u (h l) (z l) (m l) w := (zs hl).2 ▸ from_centre (zs hl).1
  have zi : Set.InjOn z C := fun _ ha _ hb he ↦ hi (csub ha) (csub hb) ((zs ha).2.symm.trans ((congrArg _ he).trans (zs hb).2))
  have mi : Set.InjOn m C := fun _ ha _ hb he ↦ zi ha hb (last_inj sqf _ _ (zs ha).1 (zs hb).1 he)
  let f : Fin 5 → V → V := ![id,h,j,z,m]
  have fi : ∀ i, Set.InjOn (f i) C := by intro i; fin_cases i; exacts [injective_id.injOn,hi.mono csub,ji.mono csub,zi,mi]
  let E := C.filter fun l ↦ ∃ i, f i l ∈ fixed
  have ecard : E.card ≤ 5*fixed.card := by
    refine (Marked.by_cover E (univ : Finset (Fin 5)) (fun i ↦ C.filter fun l ↦ f i l ∈ fixed) fixed.card ?_ (fun i _ ↦ pull_cap _ _ _ (fi i))).trans_eq (by simp)
    intro l hl; obtain ⟨hl,i,hh⟩ := mem_filter.mp hl; exact ⟨i,mem_univ _,mem_filter.mpr ⟨hl,hh⟩⟩
  let A := C.filter fun l ↦ G.Adj l w
  let B := C.filter fun l ↦ G.Adj (z l) v
  have ha : A.card ≤ 1 := by
    apply card_le_one_iff.mpr; intro a b h₁ h₂; obtain ⟨ca,ea⟩ := mem_filter.mp h₁; obtain ⟨cb,eb⟩ := mem_filter.mp h₂
    have U := P a (csub ca); have U' := P b (csub cb)
    exact short_unique sqf uw U.2.1 U'.2.1 U.1.1 U.1.2.1 ea U'.1.1 U'.1.2.1 eb
  have hb : B.card ≤ 1 := by
    apply card_le_one_iff.mpr; intro a b h₁ h₂; obtain ⟨ca,ea⟩ := mem_filter.mp h₁; obtain ⟨cb,eb⟩ := mem_filter.mp h₂
    have U := Q ca; have U' := Q cb
    exact zi ca cb (short_unique sqf uv U.2.1 U'.2.1 U.1.1 U.1.2.1 ea U'.1.1 U'.1.2.1 eb)
  let Z := T.pool {u,v,w}
  have force {l} (hl : l ∈ C) (ne : l ∉ E) (na : l ∉ A) (nb : l ∉ B) : l ∈ Z := by
    have hlD := csub hl
    have nf (i : Fin 5) : f i l ∉ fixed := fun hh ↦ ne (mem_filter.mpr ⟨hl,i,hh⟩)
    have nlw : ¬ G.Adj l w := fun a ↦ na (mem_filter.mpr ⟨hl,a⟩)
    have nzv : ¬ G.Adj (z l) v := fun a ↦ nb (mem_filter.mpr ⟨hl,a⟩)
    have U := Q hl
    by_cases ez : z l = l
    · have sw : Safe G w l := ez ▸ U.2.2
      have ⟨bu,bv⟩ := mem_pairPool.mp hlD
      have bw : w ∈ T.block l := mem_block.mpr ⟨(mem_block.mp bu).1,safe_swap sw⟩
      simp only [Z,Trace.pool,mem_filter,mem_univ,true_and,insert_subset_iff,singleton_subset_iff]; exact ⟨bu,bv,bw⟩
    obtain ⟨⟨uh,hl',lj,jv,_,_,_,hj,_,_⟩,_,_⟩ := P l hlD
    obtain ⟨⟨_,hz,zm,mw,_,_,_,hm,hw,zw⟩,_,_⟩ := U
    let c : Fin 3 → V := ![l,h l,j l]
    have ci : Injective c := by dsimp only [c]; simp only [Matrix.vecCons,Fin.cons_injective_iff]; simp [hl'.ne.symm,lj.ne,hj,Function.Injective,eq_iff_true_of_subsingleton]
    have fresh (i : Fin 3) : c i ∉ fixed := by fin_cases i; exacts [nf 0,nf 1,nf 2]
    have app : Injective (Sum.elim F.label c) := F.inj.sumElim ci (fun i a e ↦ fresh a (e ▸ mem_image_of_mem F.label (mem_univ i)))
    let S := univ.image (Sum.elim F.label c)
    have bar : Barrier G l w.val S := F.barrier free app ⟨uh,hl'.symm⟩ ⟨jv.symm,lj⟩
    have hwS : h l ∈ S := mem_image_of_mem _ (mem_univ (Sum.inr (1 : Fin 3) : QRole))
    have ml : m l ≠ l := fun e ↦ nlw (e ▸ mw)
    have zj : z l ≠ j l := fun e ↦ nzv (e ▸ jv)
    have mj : m l ≠ j l := fun e ↦ vw.2.2 ⟨_,e ▸ jv.symm,mw.symm⟩
    have outside {a : V} (hh : a ∉ fixed) (hc : ∀ i, c i ≠ a) : a ∉ S := by
      rintro hS; obtain ⟨i,_,he⟩ := mem_image.mp hS; cases i with
      | inl i => exact hh (he ▸ mem_image_of_mem F.label (mem_univ i))
      | inr i => exact hc i he
    have nzS := outside (nf 3) (by intro i; fin_cases i; exacts [Ne.symm ez,hz.ne,zj.symm])
    have nmS := outside (nf 4) (by intro i; fin_cases i; exacts [ml.symm,hm,mj.symm])
    have lw : l ≠ w.val := by
      intro e; apply nf 0; change l ∈ fixed; rw [e]; change (Subtype.val ∘ x) 6 ∈ fixed; rw [← F.ent]; exact mem_image_of_mem F.label (mem_univ (entry 6))
    have pres : Presented G l w (h l) (z l) (m l) := ⟨⟨hl'.symm,hz,zm,mw,lw,Ne.symm ez,ml.symm,hm,hw,zw⟩,S,bar,hwS,nzS,nmS⟩
    exact ((usable hl).2 (mem_filter.mpr ⟨mem_univ _,l,mem_filter.mpr ⟨mem_univ _,z l,m l,pres⟩⟩)).elim
  let W' := D.filter fun l ↦ h l ∈ W
  have cover : D ⊆ Z ∪ W' ∪ E ∪ A ∪ B := by
    intro l hl; by_cases hW : h l ∈ W
    · simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hl,hW⟩))))
    have hlC : l ∈ C := mem_filter.mpr ⟨hl,hW⟩
    simp only [mem_union]; by_cases e : l ∈ E; · exact Or.inl (Or.inl (Or.inr e))
    by_cases a : l ∈ A; · exact Or.inl (Or.inr a)
    by_cases b : l ∈ B; · exact Or.inr b
    exact Or.inl (Or.inl (Or.inl (Or.inl (force hlC e a b))))
  have hW' : W'.card ≤ W.card := pull_cap D W h hi
  have := (card_le_card cover).trans (card_union_le ..); have := card_union_le (Z ∪ W' ∪ E) A
  have := card_union_le (Z ∪ W') E; have := card_union_le Z W'
  change D.card ≤ Z.card + W.card + 197; omega

/-- Quantitative rule for *any* private six-side placement, independently of
how it was found. -/
theorem force_mult {k t : ℝ} (sqf : SquareFree G) (free : J.Free G) {x : Fin 7 → Point G p}
    (hx : (selected G p k t).admissible x) (F : OpenLift G (Subtype.val ∘ x)) :
    (1-2*t)*k - 197 ≤ ((selected G p k t).mult {x 4,x 5,x 6} : ℝ) := by
  have U := good_pair hx (by decide : (4 : Fin 7) ≠ 5); have W := good_pair hx (by decide : (4 : Fin 7) ≠ 6)
  have h := (Nat.cast_le (α := ℝ)).mpr (flag_rule sqf free F U.2.1 W.2.1 (good_pair hx (by decide : (5 : Fin 7) ≠ 6)).2.1); push_cast at h
  change _ ≤ ((raw G p).mult {x 4,x 5,x 6} : ℝ); linarith only [h,U.2.2.2,W.2.2.1]

end
end Shadow713.Host
