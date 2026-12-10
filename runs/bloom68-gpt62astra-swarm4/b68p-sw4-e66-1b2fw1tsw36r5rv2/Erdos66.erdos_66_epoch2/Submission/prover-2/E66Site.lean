import Submission.E66LayoutBase
import Submission.E66Slot
import Submission.E66Certificate

/-! Integer carriers, compressed structured keys, and macro-local biases for logarithmic basis layouts. -/
noncomputable section
namespace E66Layout
structure Native where
  guard : ℕ → ℕ
  prime : ℕ → ℕ
  guard_pos : ∀ w, 0 < guard w
  isPrime : ∀ w, (prime w).Prime
structure SitePlan extends Native where
  era : ℕ → ℕ
  layout : ℕ → Layout
  tagMod : ℕ → ℕ
  active : ℕ → Finset Link
  extra : ℕ → Finset Slot
  denom : Link → ℕ → ℕ
  color : Link → ℕ → ℕ → ℕ
  chance : ℕ → ℕ → unitInterval
abbrev Shift := ℕ → ℕ → ℕ → Link → ℕ
def SitePlan.tag (P : SitePlan) (t a : ℕ) := a % P.tagMod t
def SitePlan.idx (P : SitePlan) (t a : ℕ) := (P.layout t).macroIdx a
def Native.dat (P : Native) (s : Slot) (a : ℕ) := E66Slot.data (P.guard s.bits) (P.prime s.bits) (s.value a)
def Native.pad (P : Native) (s : Slot) (a : ℕ) := E66Slot.pad (P.guard s.bits) (s.value a)
def Native.rep (P : Native) (s : Slot) (a : ℕ) := E66Slot.coarse (P.guard s.bits) (P.prime s.bits) (s.value a)
def SitePlan.offset (P : SitePlan) (τ : Shift) (t j i : ℕ) (e : Link) : ℕ :=
  if e ∈ P.active t then τ t j i e else 0

def SitePlan.curve (P : SitePlan) (τ : Shift) (t j i : ℕ) (e : Link) (x y : ℕ) : Prop :=
  P.denom e i * y ≡ x^2 + P.denom e i * P.offset τ t j i e [MOD P.prime e.bits]
def SitePlan.allowedAt (P : SitePlan) (τ : Shift) (t a : ℕ) : Prop :=
  ∀ e ∈ (P.layout t).links, P.curve τ t (P.idx t a) (P.tag t a) e
    (P.dat e.xs a) (P.dat e.ys a)
def SitePlan.carrier (P : SitePlan) (τ : Shift) : Set ℕ := {a | P.allowedAt τ (P.era a) a}

def Slot.id (s : Slot) := Nat.pair s.start s.bits
def Link.id (e : Link) := Nat.pair e.x (Nat.pair e.y e.bits)
theorem Slot.id_injective : Function.Injective Slot.id := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exacts [by simpa [Slot.id, Nat.pair_eq_pair] using h]
theorem Link.id_injective : Function.Injective Link.id := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  exacts [by simpa [Link.id, Nat.pair_eq_pair] using h]

abbrev Observation := ℕ × ℕ × ℕ × Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ)
def SitePlan.obsAt (P : SitePlan) (t a : ℕ) : Observation :=
  (t, P.idx t a, P.tag t a,
    (P.layout t).slots.image (fun s => (s.id,P.pad s a, P.rep s a)),
    (P.layout t).links.image (fun e => (e.id,P.color e (P.tag t a) (P.dat e.xs a))),
    (P.extra t).image (fun s => (s.id,s.value a)))
def SitePlan.keyAt (P : SitePlan) (t a : ℕ) := Encodable.encode (P.obsAt t a)
def SitePlan.key (P : SitePlan) (a : ℕ) := P.keyAt (P.era a) a

def SitePlan.bias (P : SitePlan) (k : ℕ) : unitInterval :=
  match Encodable.decode (α := Observation) k with
  | some o => P.chance o.1 o.2.1
  | none => 0
@[simp] theorem SitePlan.bias_keyAt (P : SitePlan) (t a : ℕ) :
    P.bias (P.keyAt t a) = P.chance t (P.idx t a) := by
  unfold bias keyAt
  rw [Encodable.encodek]
  rfl

theorem SitePlan.keyAt_eq_iff (P : SitePlan) (s t a b : ℕ) :
    P.keyAt s a = P.keyAt t b ↔ P.obsAt s a = P.obsAt t b := by
  exact (Encodable.encode_injective (α := Observation)).eq_iff
theorem SitePlan.keyAt_info {P : SitePlan} {s t a b : ℕ} (h : P.keyAt s a = P.keyAt t b) :
    s=t ∧ P.idx s a=P.idx t b ∧ P.tag s a=P.tag t b := by
  have hh := (P.keyAt_eq_iff ..).mp h
  exact ⟨congrArg Prod.fst hh, congrArg (fun o => o.2.1) hh, congrArg (fun o => o.2.2.1) hh⟩

def SitePlan.host (P : SitePlan) (τ : Shift) : E66Certificate.Host :=
  ⟨P.carrier τ, P.key, P.bias⟩
end E66Layout
