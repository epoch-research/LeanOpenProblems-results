import Submission.E101.Weld.ArithmeticAtlas
import Submission.E101.Weld.ArithmeticMethod
import Submission.E101.Weld.ArithmeticLift

/-! # Finite arithmetic client of the physical weld

Use `F := C.descend` for an algebraic ambient field. Fix the second catalogue
in `F.K`, and its cap **after** `badPrimes F.cat`. Only then grow a crop.
This theorem does not ask for a restricted stationary adelic tuple, nor
commute an intersection over primes with a limit in probability. -/
namespace E101.Weld.Arithmetic
open Finset Local Matrix
open scoped Classical NumberField
universe u v z
noncomputable section
variable {L : Type*} [Field L] [CharZero L] {τ I σ J₀ : Type*} {m : ℕ} [NeZero m]

/-- End-to-end, deterministic, from algebraic-field placements, an uncolored
paid run and marked rank-two interpolation. `Q` is the *given wire table*
in one rational reference. Its second-pass bill is an incidence bill, not
a bound on the number of labels, on valuations, or on the readings. -/
theorem from_ambient (C : Catalogue τ I L m) (F : Descent C) (second : Catalogue σ J₀ F.K m)
    {b₂ : ℕ} (broad₂ : second.Broad b₂) : ∃ menu : Finset F.K, 0 ∉ menu ∧
    ∀ {W : Type u} {P : Type v} {D : Patch W P} {A η loss : ℝ} {s r N e b d n : ℕ} {G : Tile → Bool} {o : Tile}
      (J : Atlas D A s G C (RingHom.id L)), D.Run A s G r N e d n η → C.Broad b → m*b ≤ e →
      loss < 1 → D.Paid s G o n d η loss →
      let Z := D.kept s G o n d η
      let U := keptRows D s G o n d η
      (∀ w ∈ Z, Marked D (J.read w) U) → (1-loss)*(square o n).card ≤ Z.card ∧ r*Z.card ≤ U.card ∧
      ∃ w ∈ Z, ∃ Q : CropTable (F.atlas J) w U, ∀ {B : Type z} [Fintype B] {load : ℕ}
        (V : SecondPass Q.table second univ B load), V.bill (badPrimes F.cat) b₂ < U.card →
        ∃ core : Finset U, U.card ≤ V.bill (badPrimes F.cat) b₂ + core.card ∧ Nonempty (Fixed Q.table core menu) := by
  obtain ⟨menu,nz,finish⟩ := two_pass F.cat second broad₂
  refine ⟨menu,nz,?_⟩
  intro W P D A η loss s r N e b d n G o J H broad cost loss_lt paid Z U marked
  obtain ⟨w,hw⟩ := H.reference loss_lt paid
  obtain ⟨Q⟩ := crop_table (F.atlas J) H (F.broad _ broad) cost hw (marked w hw)
  refine ⟨H.population paid,H.kept_rows,w,hw,Q,?_⟩
  intro B _ load V hb
  obtain ⟨core,_,size,result⟩ := finish Q.table univ (fun p _ => Q.matched p) V (by simpa using hb)
  exact ⟨core,by simpa using size,result⟩

section Restore
variable {K W P : Type*} [Field K] [NumberField K] {φ : K →+* L} {C : Catalogue τ I K m} {D : Patch W P}
  {A : ℝ} {s : ℕ} {G : Tile → Bool} {J : Atlas D A s G C φ} {w : Tile} {U : Finset P}

omit [CharZero L] in
/-- Write the two returned additions on the actual ambient readings at the
reference seed. A single multiplier is selected for each original wire
name, not one per row. This makes no claim about unmarked crossings. -/
theorem CropTable.restore (Q : CropTable J w U) {core : Finset U} {menu : Finset K} (T : Fixed Q.table core menu) :
    ∃ scale : W → Lˣ, ∀ p ∈ T.kept, ∀ k, (scale (D.slot p (outRole k)) : L) • J.read w (D.slot p (outRole k)) =
      φ (T.word k 0) • ((scale (D.slot p (inRole 0)) : L) • J.read w (D.slot p (inRole 0))) +
      φ (T.word k 1) • ((scale (D.slot p (inRole 1)) : L) • J.read w (D.slot p (inRole 1))) := by
  let link i (d : Lˣ) := J.read w i = (d : L) • (φ ∘ Q.table.q i)
  let d i := if h : ∃ a, link i a then h.choose else 1
  let scale i := Units.map φ.toMonoidHom (T.scale i) / d i
  have eqn (p : U) (a : Fin 4) : (scale (D.slot p a) : L) • J.read w (D.slot p a) = φ ∘ ((T.scale (D.slot p a) : K) • Q.table.q (D.slot p a)) := by
    have ex : ∃ c, link (D.slot p a) c := Q.read p p.property a
    have he : link (D.slot p a) (d (D.slot p a)) := by simpa only [d,dif_pos ex] using ex.choose_spec
    rw [show J.read w (D.slot p a) = _ from he,smul_smul]; funext i; simp [scale,Function.comp_apply]
  refine ⟨scale,?_⟩; intro p hp k; rw [eqn,eqn,eqn,← Q.out,← Q.inp,← Q.inp,T.add p hp k]; funext j
  simp [Pi.smul_apply,Function.comp_apply]

end Restore
end
end E101.Weld.Arithmetic
