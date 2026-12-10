import Submission.SnapshotCarriers

/-! Finite-row extraction of one plane at both snapshots of a proper trisecant motion, when
one role stays fixed. All planes are defined over the row fields. -/

noncomputable section
namespace Erdos104.QuarticCarrier
open Matrix CurveTrisecant Filter Germ Finset MarkGeneric
open scoped Matrix

section Uniqueness
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
local notation "L" => algebraMap k E

private lemma multiple {p q : V k} (h : p ≠ 0) (hc : p ⨯₃ q = 0) : ∃ t : k, t • p=q := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' h).mpr hn)) hc

/-- Any two base planes containing the same nonlinear point over an extension agree.
In particular no synchronization of their original choices of normalized parameters is needed. -/
theorem plane_unique {a : V E}
    (ha : ¬ ∃ (p r : V k) (v : E), ∀ i, a i = L (p i) + L (r i)*v)
    {P Q : V k} {H G : k} (hQ : Q ≠ 0)
    (hP : (L ∘ P) ⬝ᵥ a = L H) (hG : (L ∘ Q) ⬝ᵥ a=L G) :
    ∀ x : V E, (L ∘ Q) ⬝ᵥ x = L G → (L ∘ P) ⬝ᵥ x = L H := by
  let f := Algebra.linearMap k E
  obtain ⟨ρ,hρ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)
  have h1 (r : k) : ρ (L r) = r := LinearMap.congr_fun hρ r
  let p (i) := ρ (a i)
  have h0 (R : V k) (A : k) (hx : (L ∘ R) ⬝ᵥ a = L A) : R ⬝ᵥ p = A := by
    have he := congrArg ρ hx
    simpa only [vec3_dotProduct,Function.comp_apply, ← Algebra.smul_def, map_add,map_smul,
      smul_eq_mul,h1,p] using he
  have vanish (R : V k) (A : k) (hx : (L ∘ R) ⬝ᵥ a = L A) : (L ∘ R) ⬝ᵥ (a-(L ∘ p))=0 := by
    rw [dotProduct_sub, hx, ←h0 R A hx]; simp [vec3_dotProduct]
  let r := Q ⨯₃ P
  have prod : L ∘ r = (L ∘ Q) ⨯₃ (L ∘ P) := by
    funext i; fin_cases i <;> simp [r,cross_apply]
  have hz : r=0 := by
    by_contra hn
    have n : L ∘ r ≠ 0 := fun hh ↦ hn (funext (fun i ↦ (algebraMap k E).injective (by simpa using congrFun hh i)))
    have h : (L ∘ r) ⨯₃ (a-(L ∘ p)) = 0 := by
      rw [prod,cross_cross_eq_smul_sub_smul,vanish Q G hG,vanish P H hP]; simp
    obtain ⟨v,hv⟩ := multiple n h
    refine ha ⟨p,r,v,fun j ↦ ?_⟩
    have ej : v*L (r j) = a j - L (p j) := congrFun hv j
    linear_combination -ej
  obtain ⟨t, rfl⟩ := multiple hQ hz
  have hm : L ∘ (t • Q) = (L t) • (L ∘ Q) := by funext j; simp [Algebra.smul_def]
  intro x hx; rw [hm,smul_dotProduct,hx]; rwa [hm,smul_dotProduct,hG] at hP

end Uniqueness

section Transfer
variable {K : Type*} [Field K] {J : ℕ → Type*} [∀ n, Fintype (J n)]

/-- Any selected set of marks occupies a fixed positive fraction along arbitrarily large rows.
This is the transfer back to actual finite rows; it does not assert full limiting density. -/
theorem concentrated {V : Ultrafilter (Sigma J)} (hV : (V:Filter _)≤densityFilter J)
    {S : Set (Sigma J)} (hS : S∈(V:Filter _)) :
    ∃ M : ℕ, ∃ᶠ n in atTop, Fintype.card (J n) < M*sectionCount J S n := by
  by_contra! h
  have hc : Sᶜ ∈ (V:Filter _) := by
    apply hV
    change ∀ m : ℕ, ∀ᶠ n in atTop, m * sectionCount J Sᶜᶜ n ≤ Fintype.card (J n)
    simpa only [compl_compl] using h
  exact (Eventually.and hS hc).exists.elim (fun _ hh ↦ hh.2 hh.1)

variable {m : ℕ} {ι : Type*} [Finite ι]

/-- A dense family on three bounded-degree carriers stays on one affine plane at all chosen
snapshots, on a positive proportion of true marks along arbitrarily large finite rows.
Role 0 is held fixed. The irreducibility or equality of the position carriers is not assumed;
there is no numerical degree restriction on coordinates or any density condition on times. -/
theorem snapshot_planes [CharZero K] [IsAlgClosed K]
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {D : ℕ}
    (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    (L : ι → Snapshot (Sigma J) K Sigma.fst m) (t₀ : ι)
    (fixed : ∀ t, (L t).point 0=(L t₀).point 0)
    (Z : ∀ t, PairTags N ((L t).z 1) ((L t).z 2))
    (za : ∀ t, LinearFibers N ((L t).z 0)) (wa : LinearFibers N ((L t₀).w 0))
    (wc : ∀ t, LinearFibers N ((L t).w 2)) :
    ∃ (P : ℕ → Fin 3 → K) (H : ℕ→K) (M : ℕ), ∃ᶠ n in atTop,
      Fintype.card (J n) < M * sectionCount J
        {e | P e.1 ≠ 0 ∧ ∀ t r, P e.1 ⬝ᵥ (L t).point r e = H e.1} n := by
  classical
  obtain ⟨V,hV⟩ := choose_marks_scale J hN hd
  let U := V.map Sigma.fst
  let k := BaseGerm V Sigma.fst K; let E := MarkGerm V K
  let : Algebra k E := (pull V Sigma.fst).toAlgebra
  have all (t) := (L t).generic_plane hN V hV hd (Z t) (za t) (wc t)
  obtain ⟨P,H,PP,h0⟩ := all t₀
  have A (t) : (L t).gpoint V 0=(L t₀).gpoint V 0 := by
    funext j; apply Germ.coe_eq.mpr (.of_forall (fun e ↦ congrFun (congrFun (fixed t) e) j))
  have nonline := nonlinear (transc_tag hN V hV hd (za t₀)) (transc_tag hN V hV hd wa)
  rw [← (L t₀).gpoint_eq V 0] at nonline
  have hits (t r) : (algebraMap k E ∘ P) ⬝ᵥ ((L t).gpoint V r)=algebraMap k E H := by
    obtain ⟨Q,G,nn,de⟩ := all t
    exact plane_unique nonline nn (h0 0) ((A t) ▸ de 0) _ (de r)
  have reps (j : Fin 3) : ∃ f : ℕ→K, Germ.ofFun (l:=(U:Filter ℕ)) f=P j :=
    Germ.inductionOn (P j) fun f ↦ ⟨f,rfl⟩
  choose p hp using reps
  obtain ⟨g,hg⟩ : ∃ g : ℕ→K, Germ.ofFun (l:=(U:Filter ℕ)) g=H := Germ.inductionOn H fun u ↦ ⟨u,rfl⟩
  let R (n : ℕ) (j : Fin 3) := p j n
  have n0 : ∃ j, P j≠0 := by by_contra! hn; exact PP (funext hn)
  obtain ⟨j,hj⟩ := n0
  have nh : ∀ᶠ n in (U:Filter ℕ), p j n ≠ 0 := Ultrafilter.eventually_not.mpr (fun h ↦ hj ((hp j).symm.trans (Germ.coe_eq.mpr h)))
  have ne : ∀ᶠ e : Sigma J in (V:Filter (Sigma J)), R e.1 ≠ 0 := by
    have h : ∀ᶠ e : Sigma J in (V:Filter (Sigma J)), p j e.1 ≠ 0 := nh
    exact h.mono (fun e hn hR ↦ hn (congrFun hR j))
  have hR (t r) : ∀ᶠ e : Sigma J in (V:Filter (Sigma J)), R e.1 ⬝ᵥ (L t).point r e = g e.1 := by
    have h := hits t r
    have hP' : P=fun j ↦ Germ.ofFun (l:=(U:Filter ℕ)) (p j) := funext (fun j ↦ (hp j).symm)
    rw [hP', ← hg] at h
    apply Germ.coe_eq.mp
    simp only [vec3_dotProduct,Function.comp_apply,Snapshot.gpoint] at h ⊢
    exact h
  obtain ⟨M,hM⟩ := concentrated hV (ne.and (eventually_all.mpr (fun t ↦ eventually_all.mpr (hR t))))
  exact ⟨R,g,M,hM⟩

end Transfer
end Erdos104.QuarticCarrier
