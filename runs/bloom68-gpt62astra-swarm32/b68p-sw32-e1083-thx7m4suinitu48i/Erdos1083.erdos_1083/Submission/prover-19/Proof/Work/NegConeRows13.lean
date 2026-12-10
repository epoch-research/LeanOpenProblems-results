import Submission.Proof.Work.NegRoute13
import Submission.Proof.Work.MixedWittAtlas10
import Submission.Proof.Work.NegSignature22
import Submission.Proof.Work.F311Grade20
import Submission.Proof.Work.PolarFamily32

/-! # Nonpositive whole rows of the initial negative-mode cut

`palette` first fixes exact-rank planes for every weak sign cone of the **actual** linear
forms on `MixedWitt10.W`. Neither the planes nor the selector of a plane at a vector takes
any finite population or edge mask. A `Pack` supplies the missing global nonpositivity
certificate precisely on its occupied negative slots. `bind` turns those slots into one
`NonmixedClaim22.Routing` on their union. Its discrete keys remember the original strict
sign and a plane selected by the red row alone. Only the final chart and its common point
may depend on the pair. `bindTerm` is the client for the original f311/f442 endpoint names.
-/

noncomputable section
namespace Erdos1083.NegConeRows13

open NegRoute13 PolarClaims5 NonmixedClaim22 ZoneChart MixedWitt10 Finset Matrix
open Module (finrank)
open QuadraticMap (associated)
open scoped Matrix

abbrev Model (A B : ℕ) := MixedWitt10.W (A-1) B
abbrev Rows (τ : Type*) (A B : ℕ) := τ → Model A B →ₗ[ℝ] ℝ
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev PlaneKey (τ : Type*) := Finset τ × Finset τ



def blocks (A B : ℕ) : Model A B ≃ₗ[ℝ] Eucl (A-1+1) × Eucl (B+1) :=
  (WithLp.linearEquiv 2 ℝ _).symm.prodCongr (WithLp.linearEquiv 2 ℝ _).symm

theorem blocks_form {A B : ℕ} (w : Model A B) :
    g w = ‖(blocks A B w).1‖^2 - ‖(blocks A B w).2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; rfl


def fanout (A t : ℕ) := (2^t * 2^t) * (4*(A+1)^3*A)

theorem card_names {τ : Type*} [Fintype τ] (A : ℕ) :
    Fintype.card (PlaneKey τ × ChartKey A) = fanout A (Fintype.card τ) := by
  simp only [PlaneKey, Fintype.card_prod, Fintype.card_finset, card_chartKey, fanout]

variable {A B : ℕ} {τ : Type*} [Fintype τ]


private theorem rankPos (A : ℕ) (hA : 1 ≤ A) : finrank ℝ (Eucl (A-1+1)) = A :=
  finrank_euclideanSpace_fin.trans (by omega)

abbrev Whole {a b : ℕ} (ℓ : Rows τ a b) (s : Finset τ) :=
  ∀ w, cone (fun t z ↦ ℓ t z) s w → g w ≤ 0




structure Palette (ℓ : Rows τ A B) where
  plane : Finset τ → Finset τ → Submodule ℝ (Eucl (B+1))
  rank : ∀ s k, finrank ℝ (plane s k) = A
  pick : Finset τ → Model A B → Finset τ
  covers : ∀ s, Whole ℓ s → ∀ w, cone (fun t z ↦ ℓ t z) s w →
    ‖(blocks A B w).1‖ ≤ ‖(plane s (pick s w)).orthogonalProjectionOnto (blocks A B w).2‖



theorem fixed_planes (hA : 1 ≤ A) (hAB : A ≤ B) (rows : Rows τ A B)
    (hn : ∀ w, (∀ t, 0 ≤ rows t w) → g w ≤ 0) :
    ∃ L : Finset τ → Submodule ℝ (Eucl (B+1)), (∀ k, finrank ℝ (L k) = A) ∧
      ∀ w, (∀ t, 0 ≤ rows t w) → ∃ k,
        ‖(blocks A B w).1‖ ≤ ‖(L k).orthogonalProjectionOnto (blocks A B w).2‖ := by
  let I := blocks A B
  let r (t : τ) := (rows t).comp I.symm.toLinearMap
  let l (t : τ) := (r t).comp (LinearMap.inl ℝ _ _)
  let m (t : τ) := (r t).comp (LinearMap.inr ℝ _ _)
  have split (t : τ) (u v) : l t u + m t v = rows t (I.symm (u,v)) := by
    change r t (u,0) + r t (0,v) = r t (u,v)
    rw [← map_add]; simp
  have hE := rankPos A hA
  have hF : finrank ℝ (Eucl (B+1)) = B+1 := finrank_euclideanSpace_fin
  have hneg (u v) (hw : ∀ t, 0 ≤ l t u + m t v) : ‖u‖ ≤ ‖v‖ := by
    have h := hn (I.symm (u,v)) (fun t ↦ (split t u v) ▸ hw t)
    rw [blocks_form] at h
    change ‖(I (I.symm (u,v))).1‖^2 - ‖(I (I.symm (u,v))).2‖^2 ≤ 0 at h
    rw [I.apply_symm_apply] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonpos.mp h)
  obtain ⟨L,hr,hL⟩ := ConePalette.exists_plane_list l m (by omega) hneg
  refine ⟨L, fun k ↦ (hr k).trans hE, fun w hw ↦ hL (I w).1 (I w).2 ?_⟩
  intro t
  rw [split, Prod.mk.eta, I.symm_apply_apply]
  exact hw t



def palette (hA : 1 ≤ A) (hAB : A ≤ B) (ℓ : Rows τ A B) : Palette ℓ := by
  classical
  have one (s : Finset τ) : ∃ L : Finset τ → Submodule ℝ (Eucl (B+1)),
      (∀ k, finrank ℝ (L k) = A) ∧ ∀ (hs : Whole ℓ s) w,
      cone (fun t z ↦ ℓ t z) s w → ∃ k,
        ‖(blocks A B w).1‖ ≤ ‖(L k).orthogonalProjectionOnto (blocks A B w).2‖ := by
    by_cases hs : Whole ℓ s
    · let r (t : τ) := if t ∈ s then ℓ t else -(ℓ t)
      have signed (w : Model A B) : (∀ t, 0 ≤ r t w) ↔ cone (fun t z ↦ ℓ t z) s w := by
        unfold cone
        apply forall_congr'; intro t; by_cases ht : t ∈ s <;> simp [r,ht]
      obtain ⟨L, hr, H⟩ := fixed_planes hA hAB r fun w hw ↦ hs w ((signed w).mp hw)
      exact ⟨L, hr, fun _ w hw ↦ H w ((signed w).mpr hw)⟩
    · obtain ⟨L,_,hr⟩ := ConePalette.exists_overplane (⊥ : Submodule ℝ (Eucl (B+1)))
          (a := A) (by simp) (by rw [finrank_euclideanSpace_fin]; omega)
      exact ⟨fun _ ↦ L, fun _ ↦ hr, fun h ↦ (hs h).elim⟩
  choose L rank covers using one
  choose! pick hp using fun s w (h : Whole ℓ s) (hw : cone (fun t z ↦ ℓ t z) s w) ↦ covers s h w hw
  exact ⟨L, rank, pick, fun s h w hw ↦ hp s w h hw⟩

section Rows
variable {α β W κ : Type*} [Fintype κ] {X : Finset α} {Y : Finset β} {S : Finset (α × β)}
  {test : τ → W → ℝ} {g₀ : W → ℝ} {q : α → W} {N : α → β → Prop}
  {short : κ → Finset β} {L S₀ : ℕ}
  (P : Pack X Y S test g₀ q N short L S₀)

open Classical in

def negMask : Finset (α × β) := univ.biUnion fun s : Finset τ ↦ onRows S (P.rows (.neg s))


def word (u : α) : Finset τ := match P.dest u with | .neg s => s | _ => ∅

theorem word_eq {u s} (hu : u ∈ P.rows (.neg s)) : word P u = s := by
  simp only [word, (P.row_spec.mp hu).2]

@[simp] theorem mem_negMask {z : α × β} : z ∈ negMask P ↔ z ∈ S ∧ z.1 ∈ P.rows (.neg (word P z.1)) := by
  classical
  constructor
  · intro hz
    obtain ⟨s,_,ht⟩ := mem_biUnion.mp hz
    obtain ⟨he,hu⟩ := mem_onRows.mp ht
    exact ⟨he,word_eq P hu ▸ hu⟩
  · rintro ⟨hz,hu⟩
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_onRows.mpr ⟨hz,hu⟩⟩

theorem card_negMask : (negMask P).card = ∑ s : Finset τ, (onRows S (P.rows (.neg s))).card := by
  classical
  apply card_biUnion
  intro s _ t _ hst
  refine disjoint_left.mpr fun z hs ht ↦ ?_
  exact disjoint_left.mp (P.disjoint (fun h ↦ hst (slot.neg.inj h))) (mem_onRows.mp hs).2 (mem_onRows.mp ht).2
end Rows

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}


def Palette.frame {ℓ : Rows τ A B} (M : Palette ℓ) (hA : 1 ≤ A) (hAB : A ≤ B)
    (j : V ≃ₗ[ℝ] Model A B) (hj : ∀ v, Q v = g (j v)) (n : PlaneKey τ) : Frame Q A B :=
  ofPlane (j.trans (blocks A B)) (fun v ↦ (hj v).trans (blocks_form (j v))) (rankPos A hA)
    finrank_euclideanSpace_fin hAB (M.plane n.1 n.2) (M.rank n.1 n.2)

section Bind
variable {α β κ : Type*} [Fintype κ] {X : Finset α} {Y : Finset β} {S : Finset (α × β)}
  {ℓ : Rows τ A B} {q : α → Model A B} {N : α → β → Prop} {short : κ → Finset β} {L S₀ : ℕ}
  (M : Palette ℓ) (P : Pack X Y S (fun t w ↦ ℓ t w) g q N short L S₀)

def rowKey (u : α) : PlaneKey τ := (word P u, M.pick (word P u) (q u))


theorem row_cert (hA : 1 ≤ A) (hAB : A ≤ B) (j : V ≃ₗ[ℝ] Model A B) (hj : ∀ v, Q v = g (j v))
    {u : α} {s : Finset τ} (hu : u ∈ P.rows (.neg s)) {x : V} (hx : j x = q u) :
    let v := (M.frame hA hAB j hj (rowKey M P u)).coords x
    v.1 ⬝ᵥ v.1 ≤ v.2.1 ⬝ᵥ v.2.1 := by
  apply (PlaneCoords22.certificate_iff ..).mpr
  change ‖(blocks A B (j x)).1‖ ≤ ‖(M.plane _ _).orthogonalProjectionOnto (blocks A B (j x)).2‖
  rw [hx]
  have h : u ∈ P.rows (.neg (word P u)) := word_eq P hu ▸ hu
  exact M.covers _ (P.neg_cone ⟨_,h⟩) _ (fun t ↦ (P.signs h t).le)



theorem bind (hA : 2 ≤ A) (hAB : A ≤ B) (j : V ≃ₗ[ℝ] Model A B) (hj : ∀ v, Q v = g (j v))
    (U : α → Space (Dual V)) (T : β → Space V) (x : α → V) (y : β → V)
    (hcoord : ∀ u ∈ X, j (x u) = q u) (hsub : S ⊆ X ×ˢ Y)
    (hx : ∀ u ∈ X, ℝ ∙ associated Q (x u) = U u) (hy : ∀ v ∈ Y, ℝ ∙ y v = T v)
    (hn : ∀ v ∈ Y, Q (y v) = 0) (hb : ∀ v ∈ Y, y v ≠ 0)
    (hflag : ∀ z ∈ S, Annihilates (U z.1) (T z.2)) :
    ∃ R : Routing (PlaneKey τ) Q hA hAB (negMask P) (fun z ↦ x z.1) (fun z ↦ y z.2),
      R.D = M.frame (by omega) hAB j hj ∧ ∀ z, (R.group z).1 = rowKey M P z.val.1 := by
  classical
  let D := M.frame (by omega) hAB j hj
  let key (z : negMask P) := rowKey M P z.val.1
  have ends (z : negMask P) := mem_product.mp (hsub ((mem_negMask P).mp z.property).1)
  have cert (z : negMask P) : let v := (D (key z)).coords (x z.val.1); v.1 ⬝ᵥ v.1 ≤ v.2.1 ⬝ᵥ v.2.1 := by
    exact row_cert M P _ hAB j hj ((mem_negMask P).mp z.property).2 (hcoord _ (ends z).1)
  have wit (z : negMask P) := ((D (key z)).line_iff_walls hA hAB (hx _ (ends z).1) (hy _ (ends z).2)
    (cert z) (hn _ (ends z).2) (hb _ (ends z).2)).mp (hflag _ ((mem_negMask P).mp z.property).1)
  choose K w bw rw' using wit
  let p (z : α × β) := if h : z ∈ negMask P then w ⟨z,h⟩ else 0
  have hp (z : negMask P) : p z = w z := dif_pos z.property
  exact ⟨⟨D,fun z ↦ (key z,K z),p,cert,fun z ↦ (hp z).symm ▸ bw z,fun z ↦ (hp z).symm ▸ rw' z⟩,rfl,fun _ ↦ rfl⟩
open Classical in


theorem cover_word {hA : 2 ≤ A} {hAB : A ≤ B} {x : α → V} {y : β → V}
    (R : Routing (PlaneKey τ) Q hA hAB (negMask P) (fun z ↦ x z.1) (fun z ↦ y z.2))
    (align : ∀ z, (R.group z).1 = rowKey M P z.val.1) (s : Finset τ) :
    (R.keys.filter fun k : PlaneKey τ × ChartKey A ↦ k.1.1 = s).biUnion R.piece = onRows S (P.rows (.neg s)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hz, hg⟩ := R.mem_piece.mp hz
    obtain ⟨he,hu⟩ := (mem_negMask P).mp hz
    have h : word P z.1 = s := (congrArg Prod.fst (align ⟨z,hz⟩)).symm.trans
      ((congrArg (fun k : PlaneKey τ × ChartKey A ↦ k.1.1) hg).trans (mem_filter.mp hk).2)
    exact mem_onRows.mpr ⟨he,h ▸ hu⟩
  · intro hz
    obtain ⟨he, hu⟩ := mem_onRows.mp hz
    have hm : z ∈ negMask P := (mem_negMask P).mpr ⟨he,word_eq P hu ▸ hu⟩
    let t : negMask P := ⟨z,hm⟩
    let _ : DecidableEq (PlaneKey τ) := fun a b ↦ Classical.propDecidable (a = b)
    have hkey : R.group t ∈ R.keys := mem_image.mpr ⟨t,mem_attach _ _,rfl⟩
    exact mem_biUnion.mpr ⟨R.group t,mem_filter.mpr ⟨hkey,
      (congrArg Prod.fst (align t)).trans (word_eq P hu)⟩, R.mem_piece.mpr ⟨hm,rfl⟩⟩



theorem retain_keys {hA : 2 ≤ A} {hAB : A ≤ B} {x : α → V} {y : β → V}
    (hsub : S ⊆ X ×ˢ Y)
    (R : Routing (PlaneKey τ) Q hA hAB (negMask P) (fun z ↦ x z.1) (fun z ↦ y z.2)) :
    (L-1)*S.card ≤ S₀ + L*((∑ t : τ, (onRows S (P.rows (.wall t))).card) +
      (∑ k ∈ R.keys, (R.piece k).card) + ∑ i : κ, (onRows S (P.rows (.mixed i))).card) := by
  classical
  let _ : DecidableEq (α × β) := fun a b ↦ Classical.propDecidable (a = b)
  have he : (∑ k ∈ R.keys, (R.piece k).card) = (negMask P).card :=
    (card_biUnion (s := R.keys) (t := R.piece) (fun _ _ _ _ h ↦ R.disjoint h)).symm.trans (congrArg card R.cover)
  rw [he, card_negMask P]
  exact P.retain hsub
end Bind



theorem card_keys_le {e : Type*} {T : Finset e} {q b : e → V} {hA : 2 ≤ A} {hAB : A ≤ B}
    {t : ℕ} (ht : Fintype.card τ ≤ t) (R : Routing (PlaneKey τ) Q hA hAB T q b) :
    R.keys.card ≤ fanout A t := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  calc R.keys.card ≤ Fintype.card (PlaneKey τ × ChartKey A) := card_le_univ _
       _ = _ := card_names A
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)






























section Original
open PolarForest32

open Classical in


def total {α W : Type*} [Zero W] {X : Finset α} (v : X → W) (u : α) : W :=
  if h : u ∈ X then v ⟨u,h⟩ else 0

@[simp] theorem total_mem {α W : Type*} [Zero W] {X : Finset α} (v : X → W) (u : X) :
    total v u.val = v u := dif_pos u.property

abbrev Parent (A B : ℕ) := TermInput RealCanon .neg A B 0 0
abbrev Family (A B : ℕ) := termFamily RealCanon .neg A B 0 0

variable {κ : Type*} [Fintype κ] (i : Parent A B) {ℓ : Rows τ A B}
  {S : Finset ((Family A B).Pair i)} {q : Space (Dual i.A.V) → Model A B}
  {short : κ → Finset (Space i.A.V)} {L S₀ : ℕ}
  (P : Pack i.X i.Y S (fun t w ↦ ℓ t w) g q Annihilates short L S₀)




theorem bindTerm (hA : 2 ≤ A) (hAB : A ≤ B) {G : QuadricCore.Good (associated i.A.Q)}
    {x : i.X → i.A.V} {y : i.Y → i.A.V} (grade : NegGradeOne i.A.Q G x y)
    (j : i.A.V ≃ₗ[ℝ] Model A B) (hj : ∀ v, i.A.Q v = g (j v))
    (hq : ∀ u : i.X, j (x u) = q u.val) (hS : S ⊆ (Family A B).flags i) :
    let M := palette (by omega : 1 ≤ A) hAB ℓ
    ∃ R : Routing (PlaneKey τ) i.A.Q hA hAB (negMask P) (fun z ↦ total x z.1) (fun z ↦ total y z.2),
      R.D = M.frame (by omega) hAB j hj ∧ ∀ z, (R.group z).1 = rowKey M P z.val.1 := by
  apply bind _ P hA hAB j hj id id
  · intro u hu; simpa only [total, dif_pos hu] using hq ⟨u,hu⟩
  · exact hS.trans ((Family A B).flags_sub i)
  · intro u hu; simpa only [total, dif_pos hu, id_eq] using grade.red_span ⟨u,hu⟩
  · intro v hv; simpa only [total, dif_pos hv, id_eq] using grade.blue_span ⟨v,hv⟩
  · intro v hv; simpa only [total, dif_pos hv] using grade.blue_null ⟨v,hv⟩
  · intro v hv; simpa only [total, dif_pos hv] using grade.blue_ne_zero ⟨v,hv⟩
  · exact fun _ he ↦ (mem_flags.mp (hS he)).2.2


















theorem exists_model (hA : 1 ≤ A) :
    ∃ j : i.A.V ≃ₗ[ℝ] Model A B, ∀ v, i.A.Q v = g (j v) := by
  obtain ⟨pos,neg,hp,hn,I,hpdim,hndim,hI⟩ := exists_euclidean_split i.A.Q i.hdim i.hadm.1 i.hadm.2.1
  have hp' : Module.finrank ℝ (EuclideanSpace ℝ pos) = A-1+1 := by omega
  let c := PlaneCoords22.blockCoords hp'
  let d := PlaneCoords22.blockCoords hndim
  refine ⟨I.trans (c.prodCongr d),fun v ↦ ?_⟩
  rw [hI v, g]; simp only [pow_two]
  change _ = c (I v).1 ⬝ᵥ c (I v).1 - d (I v).2 ⬝ᵥ d (I v).2
  rw [PlaneCoords22.blockCoords_dot, PlaneCoords22.blockCoords_dot,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, pow_two, pow_two]
























end Original
end Erdos1083.NegConeRows13
