import Submission.E101.Additive.PacketCircuit
import Submission.E101.Additive.PacketSlots
import Submission.E101.Additive.PacketScale

/-! # One addition on the actual redraw

Only the names of the designated packets have to be private across the
many outer occurrences. Neither their scales nor their model parameters
are assumed to glue. -/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Finset
open scoped Classical

def matesOf {N : Type*} (b : Bank) (name : Slot (role b) → N) (inj : Function.Injective name) : Mates N where
  lo := name ∘ low b
  hi := name ∘ high b
  distinct := inj.comp (low_injective b)
  moved := fun h => low_moved b (inj h)

/-- Hypothesis at the designated tile only. `HasColumns` is much stronger:
it gives this same law and common generators throughout its outer occurrence. -/
def Designated {N : Role → Type*} (p : Point ℝ) (Y : Drawing N) (n : (r : Role) → Slot r → N r) : Prop :=
  ∃ (G : Factor → Vec) (U : Role → Vec), U C = U A + U B ∧
    ∀ b j, Rep (Y (role b) (n (role b) j)) (U (role b) + ∑ f, p.eval (phi (role b) j f) • G f)

theorem designated_of_columns {I : Type} {N : Role → Type*} {p : I → Point ℝ} {Y : Drawing N}
    {n : I → (r : Role) → Slot r → N r} (h : HasColumns p (fun i r j => Y r (n i r j))) (i : I) :
    Designated (p i) Y (n i) := by
  obtain ⟨G,U,_,law,rep⟩ := h
  exact ⟨G,U i,by simpa [out,rho] using law i false,fun b j => rep i _ j⟩

private theorem fits_model {N : Type*} {Y : N → Vec} (p : Point ℝ) (b : Bank) (name : Slot (role b) → N)
    (inj : Function.Injective name) (G : Factor → Vec) (x : Vec)
    (rep : ∀ j, Rep (Y (name j)) (x + ∑ f, p.eval (phi (role b) j f) • G f)) :
    Fits (matesOf b name inj) Y x (G 3) := by
  let y (i : Fin 5) := x + ∑ f, p.eval (phi (role b) (low b i) f) • G f
  refine ⟨y,by simp [y,phi_low],fun i => rep _,?_⟩
  intro i
  convert! rep (high b i) using 1
  simp [y,phi_pair,add_smul,Finset.sum_add_distrib,ite_smul,add_assoc]

/-- A synchronized readout per private scalar key; the range/injectivity
and line-count conclusions apply to the used keys only. In particular the
sums are on nonzero representatives of the **lifted** zero slots. -/
theorem synchronized {O : Type*} [Fintype O] {N : Role → Type*} [∀ r, Fintype (N r)]
    (p : O → Point ℝ) (Y : Drawing N) (name : O → (r : Role) → Slot r → N r)
    (key : Bank → O → ℝ) (inj : ∀ o b, Function.Injective (name o (role b)))
    (same : ∀ b i j, key b i = key b j → name i (role b) = name j (role b))
    (identify : ∀ b i j, name i (role b) (low b 0) = name j (role b) (low b 0) → key b i = key b j)
    (cap : ∀ b, BankCap (Y (role b))) (model : ∀ o, Designated (p o) Y (name o)) :
    ∃ R : Bank → ℝ → Vec, (∀ o, R 0 (key 0 o) + R 1 (key 1 o) = R 2 (key 2 o)) ∧
      (∀ b o, Rep (Y (role b) (name o (role b) (low b 0))) (R b (key b o))) ∧
      (∀ b, (Set.range (key b)).InjOn (R b)) ∧
      ∀ b, Sampler.LineCap (univ.image (R b ∘ key b)) := by
  choose G U law rep using model
  let m (b : Bank) o := matesOf b (name o (role b)) (inj o b)
  have fit (b o) : Fits (m b o) (Y (role b)) (U o (role b)) (G o 3) :=
    fits_model (p o) b _ _ _ _ (rep o b)
  obtain ⟨f,nz⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun o => G o 3)
    (fun o => ((fit 0 o).independent (cap 0)).ne_zero 1)
  have priv (b i j) (h : key b i = key b j) : m b i = m b j := by
    apply Mates.ext <;> funext k <;> exact congrFun (same b i j h) _
  choose R eqn ir lc using fun b => private_read (key b) (m b) (priv b) (identify b) (cap b)
    (fun o => U o (role b)) (fun o => G o 3) (fit b) f nz
  refine ⟨R,?_,?_,ir,?_⟩
  · intro o; rw [eqn,eqn,eqn]; change _ = (f (G o 3))⁻¹ • U o C
    rw [law,smul_add]; rfl
  · intro b o; rw [eqn]; exact (fit b o).base.trans ⟨_,inv_ne_zero (nz o),rfl⟩
  · intro b; convert! lc b using 1; ext v; simp

end E101.Terminal.Packet
