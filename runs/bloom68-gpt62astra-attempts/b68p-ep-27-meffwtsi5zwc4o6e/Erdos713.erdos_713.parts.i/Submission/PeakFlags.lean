import Submission.PeakBlowup

/-! Projections of flags into the binary blowup. Private witnesses of mismatched ports
must lie over the centre. In particular at most `mu k` ports per line can be incorrect. -/

namespace E713.Peak
open Gate Finset SimpleGraph
noncomputable section

variable {F : Type*} [Field F] {k : ℕ}

abbrev Placement (k : ℕ) (F : Type*) [Field F] :=
  (graph k).Copy (blow (binaryPolarity F) (r k))

abbrev proj (e : Placement k F) (x : Vertex k) := (e x).1
abbrev label (e : Placement k F) (l : Fin 8) := proj e (anchor (.inl l))
abbrev contact (t : Test k) (l : Fin 8) : Port k := .inl (t,l)

theorem proj_inc (e : Placement k F) {x y : Vertex k} (h : (graph k).Adj x y) :
    BinaryInc (proj e x) (proj e y) := (e.toHom.map_rel h).2

theorem attached_contact {t : Test k} {l : Fin 8} (h : l ∈ support t) :
    attached (.inr t) (contact t l) := ⟨rfl, h⟩

theorem port_center (e : Placement k F) {f : Flag k} {z : Port k} (ha : attached f z) :
    BinaryInc (proj e (port z)) (proj e (center f)) := proj_inc e ha

theorem witness_proj (e : Placement k F) {f : Flag k} {z : Port k} (ha : attached f z)
    (hw : proj e (port z) ≠ proj e (anchor f)) (i : Fin (width f)) :
    proj e (witness f z ha i) = proj e (center f) :=
  binary_join_unique hw (proj_inc e (show (graph k).Adj (port z) (witness f z ha i) from rfl))
    (proj_inc e (show (graph k).Adj (anchor f) (witness f z ha i) from rfl))
    (port_center e ha) (proj_inc e (show (graph k).Adj (anchor f) (center f) from rfl))

theorem witness_flag_eq {f g : Flag k} {z z' : Port k} {ha : attached f z} {hb : attached g z'}
    {i j} (h : witness f z ha i = witness g z' hb j) : f = g :=
  congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj h))

theorem witness_vars_eq {f : Flag k} {z z' : Port k} {ha : attached f z} {hb : attached f z'}
    {i j} (h : witness f z ha i = witness f z' hb j) : z = z' ∧ i = j := by
  simpa [witness] using h

theorem vertex_capacity (e : Placement k F) {T : Type*} [Fintype T] (a : T → Vertex k)
    (ha : Function.Injective a) {pt : F × F} (hp : ∀ t, proj e (a t) = pt) :
    Fintype.card T ≤ r k :=
  fiber_capacity (fun t => e (a t)) (e.injective.comp ha) hp

/-- Disjoint batches of private witnesses, indexed by all mismatched ports in `S`. -/
theorem mismatched_capacity (e : Placement k F) (f : Flag k) (S : Finset (Port k))
    (ha : ∀ z ∈ S, attached f z) (hw : ∀ z ∈ S, proj e (port z) ≠ proj e (anchor f)) :
    S.card * width f ≤ r k := by
  let a (x : S × Fin (width f)) := witness f x.1.val (ha _ x.1.prop) x.2
  have hinj : Function.Injective a := by
    rintro ⟨z,i⟩ ⟨z',i'⟩ he
    obtain ⟨hz, hi⟩ := witness_vars_eq he
    exact Prod.ext (Subtype.ext hz) hi
  simpa using vertex_capacity e a hinj (fun x => witness_proj e _ (hw _ x.1.prop) x.2)

open Classical in
def wrongPorts (e : Placement k F) : Finset (Port k) :=
  univ.filter fun z => proj e (port z) ≠ label e (line z)

def wrongAt (e : Placement k F) (l : Fin 8) := (wrongPorts e).filter fun z => line z = l

@[simp] theorem mem_wrongPorts {e : Placement k F} {z : Port k} :
    z ∈ wrongPorts e ↔ proj e (port z) ≠ label e (line z) := by classical simp [wrongPorts]

@[simp] theorem mem_wrongAt {e : Placement k F} {l z} :
    z ∈ wrongAt e l ↔ proj e (port z) ≠ label e (line z) ∧ line z = l := by simp [wrongAt]

theorem wrongAt_le (e : Placement k F) (hk : 0 < k) (l : Fin 8) :
    (wrongAt e l).card ≤ mu k := by
  have h := mismatched_capacity e (.inl l) (wrongAt e l) (fun z hz => (mem_wrongAt.mp hz).2)
    (fun z hz => by obtain ⟨hw, rfl⟩ := mem_wrongAt.mp hz; exact hw)
  have he : r k = mu k * u k := by dsimp [r, mu, u]; ring
  exact Nat.le_of_mul_le_mul_right (he ▸ h : (wrongAt e l).card * u k ≤ mu k * u k)
    (pow_pos hk _)

theorem wrongPorts_le (e : Placement k F) (hk : 0 < k) :
    (wrongPorts e).card ≤ 8 * mu k := calc
  _ = ∑ l : Fin 8, (wrongAt e l).card :=
    card_eq_sum_card_fiberwise (f := line) fun _ _ => mem_univ _
  _ ≤ ∑ _ : Fin 8, mu k := sum_le_sum fun l _ => wrongAt_le e hk l
  _ = _ := by simp

/-- A clean test has the right line-anchor projection at every active contact. -/
def Clean (e : Placement k F) (t : Test k) : Prop :=
  ∀ l ∈ support t, proj e (port (contact t l)) = label e l

open Classical in
def spoiled (e : Placement k F) : Finset (Test k) := univ.filter fun t => ¬ Clean e t

@[simp] theorem mem_spoiled {e : Placement k F} {t : Test k} : t ∈ spoiled e ↔ ¬ Clean e t := by
  classical simp [spoiled]

theorem spoiled_le (e : Placement k F) (hk : 0 < k) : (spoiled e).card ≤ 8 * mu k := by
  classical
  have hw (t : spoiled e) : ∃ l, proj e (port (contact t.val l)) ≠ label e l := by
    by_contra! hn
    exact (mem_spoiled.mp t.prop) fun l _ => hn l
  choose l hl using hw
  let a (t : spoiled e) : wrongPorts e := ⟨contact t.val (l t), mem_wrongPorts.mpr (hl t)⟩
  have hinj : Function.Injective a := by
    intro t t' he
    exact Subtype.ext (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he)))
  exact (card_le_card_of_injective hinj).trans (wrongPorts_le e hk)

theorem clean_inc (e : Placement k F) {t : Test k} (hc : Clean e t) {l : Fin 8}
    (hl : l ∈ support t) : BinaryInc (proj e (center (.inr t))) (label e l) := by
  rw [← hc l hl]
  exact (port_center e (attached_contact hl)).symm

theorem main_concurrent (e : Placement k F) (hk : 0 < k) (p : Fin 7) :
    ∃ pt, ∀ l ∈ row p, BinaryInc pt (label e l) := by
  suffices ∃ i : Fin (mainCount k), Clean e (.inl (p,i)) by
    obtain ⟨i,hi⟩ := this
    exact ⟨_, fun _ hl => clean_inc e hi hl⟩
  by_contra! hn
  let a (i : Fin (mainCount k)) : spoiled e := ⟨.inl (p,i), mem_spoiled.mpr (hn i)⟩
  have hinj : Function.Injective a := fun _ _ he =>
    congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val he))
  have hc : mainCount k ≤ (spoiled e).card := by simpa using Fintype.card_le_of_injective a hinj
  have := spoiled_le e hk
  unfold mainCount at hc
  omega

end
end E713.Peak
