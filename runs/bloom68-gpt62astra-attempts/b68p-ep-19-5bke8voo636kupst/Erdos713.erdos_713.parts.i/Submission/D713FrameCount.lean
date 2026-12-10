import Submission.D713FramePairs

/-! Five bounded families of exceptional corner tuples. They are images of
explicit decoding maps, so even failures involving *derived* points are
charged with their correct multiplicities. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph BookBounds Function
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

abbrev Join (G : SimpleGraph V) (x y z : V) := G.Adj x z ∧ G.Adj y z

def J (G : SimpleGraph V) (x y : V) := if h : ∃ z, Join G x y z then h.choose else x

theorem flags {x y : V} (h : OK G x y) : Join G x y (J G x y) := by
  rw [J,dif_pos h.2.2]; exact h.2.2.choose_spec

theorem reconstruct (sf : SquareFree G) {x y z : V} (ne : x ≠ y) (hz : Join G x y z) : J G x y = z := by
  have h : ∃ v, Join G x y v := ⟨z,hz⟩
  rw [J,dif_pos h]; exact sf ne h.choose_spec.1 h.choose_spec.2 hz.1 hz.2

variable [Fintype V] {D : ℕ}
/-- Local indices for every incidence; unused indices in a padded pencil are
not additional copies of any line. -/
structure Lists (G : SimpleGraph V) (D : ℕ) where
  idx : (x : V) → nbr G x ↪ Fin D

def lists (h : ∀ x, (nbr G x).card ≤ D) : Lists G D :=
  ⟨fun x ↦ (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin] using h x)).some⟩

variable (M : Lists G D)
def Lists.get (x : V) (i : Fin D) := if h : ∃ t, M.idx x t = i then h.choose.val else x

def Lists.tag {x y : V} (h : G.Adj x y) := M.idx x ⟨y,mem_nbr.mpr h⟩

@[simp] theorem Lists.get_tag {x y : V} (h : G.Adj x y) : M.get x (M.tag h) = y := by
  let t : nbr G x := ⟨y,mem_nbr.mpr h⟩
  have hit : ∃ u, M.idx x u = M.tag h := ⟨t,rfl⟩
  rw [Lists.get,dif_pos hit]; exact congrArg Subtype.val ((M.idx x).injective hit.choose_spec)

abbrev Quad (V : Type*) := Fin 4 → V
abbrev Code (G : SimpleGraph V) (D : ℕ) :=
  ((bad G) × V × V) ⊕ ((V × V) × (Fin 3 → Fin D)) ⊕
  ((bad G) × (Fin 4 → Fin D)) ⊕ ((bad G) × (Fin 4 → Fin D)) ⊕ ((bad G) × (Fin 4 → Fin D))

/-- The four slots in the last code describe two lines through each diagonal;
crossing the resulting two pairs recovers all four corners. -/
def decode : Code G D → Quad V
  | .inl (p,c,d) => ![p.val.1,p.val.2,c,d]
  | .inr (.inl ((l,d),i)) => ![M.get l (i 0), M.get l (i 1), M.get l (i 2),d]
  | .inr (.inr (.inl (p,i))) => ![M.get p.val.1 (i 0), M.get p.val.1 (i 1), M.get p.val.2 (i 2), M.get p.val.2 (i 3)]
  | .inr (.inr (.inr (.inl (p,i)))) =>
    let r := J G p.val.1 p.val.2
    let u := M.get p.val.2 (i 1)
    ![p.val.1, M.get r (i 0), M.get u (i 2), M.get u (i 3)]
  | .inr (.inr (.inr (.inr (p,i)))) =>
    let r := M.get p.val.1 (i 0); let u := M.get p.val.1 (i 1)
    let c := M.get p.val.2 (i 2); let v := M.get p.val.2 (i 3)
    ![J G r c,J G r v,J G u c,J G u v]

def junk := univ.image fun t : Equiv.Perm (Fin 4) × Code G D ↦ decode M t.2 ∘ t.1

theorem junk_bound (n : ℕ) (hn : Fintype.card V = n) :
    (junk M).card ≤ 24*((bad G).card*n^2 + n^2*D^3 + 3*(bad G).card*D^4) := by
  apply card_image_le.trans
  simp only [card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Code,Fintype.card_sum,
    Fintype.card_coe,Fintype.card_fun,hn]
  norm_num [Nat.factorial]; ring_nf; rfl

structure Rules (G : SimpleGraph V) (a b c d : V) : Prop where
  pair : OK G a b
  off : ∀ {l}, Join G a b l → ¬G.Adj c l
  opp : ∀ {r u}, Join G a b r → Join G c d u → OK G r u
  mix : ∀ {r u x}, Join G a b r → Join G c d u → Join G r u x → a ≠ x → OK G a x
  cross : ∀ {r u s v x y}, Join G a b r → Join G c d u → Join G a c s → Join G b d v →
    Join G r u x → Join G s v y → r ≠ s → r ≠ v → u ≠ s → u ≠ v → OK G x y

private def badName (x y : V) (h : ¬ OK G x y) : bad G := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem rules_of_omitted (sf : SquareFree G) {a b c d : V}
    (abs : ∀ t, decode M t ≠ ![a,b,c,d]) : Rules G a b c d := by
  constructor
  · by_contra h; exact abs (.inl (badName a b h,c,d)) rfl
  · intro l hab hc
    apply abs (.inr (.inl ((l,d),![M.tag hab.1.symm,M.tag hab.2.symm,M.tag hc.symm])))
    simp [decode]
  · intro r u hr hu; by_contra h
    apply abs (.inr (.inr (.inl (badName r u h,![M.tag hr.1.symm,M.tag hr.2.symm,M.tag hu.1.symm,M.tag hu.2.symm]))))
    simp [decode,badName]
  · intro r u x hr hu hx ne; by_contra h
    apply abs (.inr (.inr (.inr (.inl (badName a x h,![M.tag hr.2.symm,M.tag hx.2.symm,M.tag hu.1.symm,M.tag hu.2.symm])))))
    simp [decode,badName,reconstruct sf ne (show Join G a x r from ⟨hr.1,hx.1.symm⟩)]
  · intro r u s v x y hr hu hs hv hx hy nrs nrv nus nuv; by_contra h
    apply abs (.inr (.inr (.inr (.inr (badName x y h,![M.tag hx.1.symm,M.tag hx.2.symm,M.tag hy.1.symm,M.tag hy.2.symm])))))
    simp [decode,badName,reconstruct sf nrs (show Join G r s a from ⟨hr.1.symm,hs.1.symm⟩),
      reconstruct sf nrv (show Join G r v b from ⟨hr.2.symm,hv.1.symm⟩),
      reconstruct sf nus (show Join G u s c from ⟨hu.1.symm,hs.2.symm⟩),
      reconstruct sf nuv (show Join G u v d from ⟨hu.2.symm,hv.2.symm⟩)]

theorem clean_rules (sf : SquareFree G) {q : Quad V} (hq : q ∉ junk M)
    (p : Fin 4 → Fin 4) (hp : Bijective p) : Rules G (q (p 0)) (q (p 1)) (q (p 2)) (q (p 3)) := by
  apply rules_of_omitted M sf
  intro t ht; apply hq
  let e := Equiv.ofBijective p hp
  apply mem_image.mpr; refine ⟨(e.symm,t),mem_univ _,?_⟩
  change decode M t ∘ e.symm = q
  have eq : decode M t = q ∘ e := by rw [ht]; funext i; fin_cases i <;> rfl
  rw [eq]; funext i; simp

end
end D713.Frame
