import Mathlib

/-! Measurable projective quotient charts over a countable field. -/
noncomputable section
namespace E101QuotChart24
open Set Function Matrix.ProjGenLinGroup
open scoped MatrixGroups Pointwise

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {d : ℕ}
local notation "V" => ι → K
local notation "Q" n:max => Fin n → K

def linIso : GL ι K ≃* (V ≃ₗ[K] V) := Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)
@[simp] lemma linIso_apply (M : GL ι K) (v : V) : linIso M v = M • v := rfl

omit [DecidableEq ι] in
theorem countable_flats [Countable K] : Countable (Submodule K V) :=
  have h : Function.Surjective (fun s : Finset V => Submodule.span K (s : Set V)) := IsNoetherian.noetherian
  h.countable

lemma scalar_flat (u : Kˣ) (W : Submodule K V) : Matrix.GeneralLinearGroup.scalar ι u • W = W := by
  ext v
  change (∃ w, w ∈ W ∧ Matrix.GeneralLinearGroup.scalar ι u • w = v) ↔ v ∈ W
  have he (w : V) : Matrix.GeneralLinearGroup.scalar ι u • w = (u : K) • w := by simp [Units.smul_def]
  simp only [he]
  constructor
  · rintro ⟨w,hw,rfl⟩; exact W.smul_mem _ hw
  · intro h; exact ⟨((u⁻¹ : Kˣ) : K) • v, W.smul_mem _ h, by simp [smul_smul]⟩

instance flatAction : MulAction PGL(ι,K) (Submodule K V) := mulActionOfGL scalar_flat
@[simp] lemma mk_smul_flat (M : GL ι K) (W : Submodule K V) : (.mk M : PGL(ι,K)) • W = W.map (linIso M).toLinearMap := rfl

@[simp] lemma rank_action (g : PGL(ι,K)) (W : Submodule K V) : Module.finrank K ↥(g • W) = Module.finrank K W := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M => exact (linIso M).finrank_map_eq W

@[simp] lemma map_top_iff (g : PGL(ι,K)) (W : Submodule K V) : g • W = ⊤ ↔ W = ⊤ := by
  have htop (g : PGL(ι,K)) : g • (⊤ : Submodule K V) = ⊤ := by
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk M => rw [mk_smul_flat, Submodule.map_top, LinearMap.range_eq_top]; exact (linIso M).surjective
  exact ⟨fun h => smul_left_cancel g (h.trans (htop g).symm), fun h => h.symm ▸ htop g⟩

abbrev Flat (K ι : Type*) [Field K] [Fintype ι] (d : ℕ) := {W : Submodule K (ι → K) // Module.finrank K ((ι → K) ⧸ W) = d}

instance actFlat : MulAction PGL(ι,K) (Flat K ι d) where
  smul g W := ⟨g • W.1, by
    obtain ⟨M,rfl⟩ := mk_surjective g
    exact (Submodule.Quotient.equiv W.1 _ (linIso M) rfl).finrank_eq.symm.trans W.2⟩
  one_smul W := Subtype.ext (one_smul _ W.1)
  mul_smul g h W := Subtype.ext (mul_smul g h W.1)

@[simp] lemma flat_smul_val (g : PGL(ι,K)) (W : Flat K ι d) : (g • W).1 = g • W.1 := rfl

def coord (W : Flat K ι d) : (V ⧸ W.1) ≃ₗ[K] Q d := LinearEquiv.ofFinrankEq _ _ (W.2.trans (Module.finrank_fin_fun K).symm)

def proj (W : Flat K ι d) : V →ₗ[K] Q d := (coord W).toLinearMap.comp W.1.mkQ
omit [DecidableEq ι] in
lemma proj_surjective (W : Flat K ι d) : Surjective (proj W) := (coord W).surjective.comp W.1.mkQ_surjective
omit [DecidableEq ι] in
lemma ker_proj (W : Flat K ι d) : (proj W).ker = W.1 := by ext v; change (coord W) (W.1.mkQ v) = 0 ↔ _; simp

/-- Quotient GL map in the fixed k^d coordinate frame. Its GL definition is useful
for transporting actual homogeneous representatives prior to projectivization. -/
def change (M : GL ι K) (W : Flat K ι d) : GL (Fin d) K := linIso.symm <|
  (coord W).symm ≪≫ₗ Submodule.Quotient.equiv W.1 _ (linIso M) rfl ≪≫ₗ coord ((mk M) • W)

lemma change_apply (M : GL ι K) (W : Flat K ι d) (v : V) : change M W • proj W v = proj (mk M • W) (M • v) := by
  rw [← linIso_apply, change, MulEquiv.apply_symm_apply]
  change (coord (mk M • W)) ((Submodule.Quotient.equiv W.1 _ (linIso M) rfl) ((coord W).symm ((coord W) (W.1.mkQ v)))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

lemma gl_ext (M L : GL ι K) (h : ∀ v : V, M • v = L • v) : M = L := linIso.injective (LinearEquiv.ext h)

lemma change_mul (M L : GL ι K) (W : Flat K ι d) : change (M*L) W = change M (mk L • W) * change L W := by
  apply gl_ext; intro v; obtain ⟨v,rfl⟩ := proj_surjective W v
  simp only [mul_smul, change_apply, map_mul]

lemma change_scalar (c : Kˣ) (W : Flat K ι d) : change (Matrix.GeneralLinearGroup.scalar ι c) W = Matrix.GeneralLinearGroup.scalar (Fin d) c := by
  apply gl_ext; intro v; obtain ⟨v,rfl⟩ := proj_surjective W v
  rw [change_apply, mk_scalar, one_smul]; simp [Units.smul_def]

lemma change_projective_eq {M L : GL ι K} (h : mk M = mk L) (W : Flat K ι d) : mk (change M W) = mk (change L W) := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  rw [change_mul, mk_scalar, one_smul, change_scalar, map_mul, mk_scalar, mul_one]

/-- Projective quotient cocycle, with moving rational kernel. -/
def pChange (g : PGL(ι,K)) (W : Flat K ι d) : PGL(d,K) := mk (change (mk_surjective g).choose W)

lemma pChange_mk (M : GL ι K) (W : Flat K ι d) : pChange (mk M) W = mk (change M W) :=
  change_projective_eq (mk_surjective _).choose_spec _

lemma pChange_mul (g h : PGL(ι,K)) (W : Flat K ι d) : pChange (g*h) W = pChange g (h • W) * pChange h W := by
  obtain ⟨M,rfl⟩ := mk_surjective g; obtain ⟨L,rfl⟩ := mk_surjective h
  rw [← map_mul, pChange_mk, change_mul, map_mul, pChange_mk, pChange_mk]

def pre (W : Flat K ι d) (B : Submodule K (Q d)) : Submodule K V := B.comap (proj W)

omit [DecidableEq ι] in
lemma le_pre (W : Flat K ι d) (B : Submodule K (Q d)) : W.1 ≤ pre W B := by
  simpa only [ker_proj, pre] using (proj W).ker_le_comap (p := B)

omit [DecidableEq ι] in
lemma pre_eq_self_iff (W : Flat K ι d) (B : Submodule K (Q d)) : pre W B = W.1 ↔ B = ⊥ := by
  have hh : pre W ⊥ = W.1 := ker_proj W
  exact ⟨fun h => Submodule.comap_injective_of_surjective (proj_surjective W) (h.trans hh.symm), fun h => h.symm ▸ hh⟩

omit [DecidableEq ι] in
lemma pre_eq_top_iff (W : Flat K ι d) (B : Submodule K (Q d)) : pre W B = ⊤ ↔ B = ⊤ := by
  exact ⟨fun h => Submodule.comap_injective_of_surjective (proj_surjective W) (h.trans (Submodule.comap_top (proj W)).symm), fun h => h.symm ▸ Submodule.comap_top (proj W)⟩

lemma pre_action (g : PGL(ι,K)) (W : Flat K ι d) (B : Submodule K (Q d)) : pre (g • W) (pChange g W • B) = g • pre W B := by
  obtain ⟨M,rfl⟩ := mk_surjective g
  ext v
  obtain ⟨v,rfl⟩ := (linIso M).surjective v
  rw [pChange_mk, mk_smul_flat (change M W), mk_smul_flat M (pre W B)]
  change proj (mk M • W) (M • v) ∈ B.map (linIso (change M W)).toLinearMap ↔ _
  rw [← change_apply, ← linIso_apply (change M W)]
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

#print axioms pChange_mul
#print axioms pre_action
end E101QuotChart24
