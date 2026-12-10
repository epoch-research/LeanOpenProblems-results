import Submission.WireTransfer.CoverRead

/-! # Counts for undefined joins and meets

We only charge *distinct* missing pairs. Each such pair has multiplicity
at most `q^7` in each relevant lookup. For a missing meet involving a ray,
we record both points used to generate that ray as bounded neighbor indices.
-/

namespace Erdos713.WGeo.Cover

variable {P : Type*} [Finite P] {R : P → P → Prop} {q : ℕ} (h : Caps R q)
include h

theorem missUV_le : Budget (MissUV (R := R)) (missingCount R * q^7) := by
  let d : {x // MissUV (R := R) x} → Input R := Subtype.val
  have a := Key.missing (fun x => (d x).U) (fun x => (d x).V) (R := R) (fun x => x.property)
  have r := Key.free h.order (fun x => (d x).r)
  apply (a.and ((readRow h d).and r)).budget (le_of_eq (by ring))
  rintro x y ⟨⟨eu,ev⟩,⟨eg,ep⟩,er⟩
  exact Subtype.ext (Input.ext eg ep eu ev er)

theorem missRay_le (b : Bool) (i : Fin 3) : Budget (fun x : Input R => MissRay x b i)
    (missingCount R * q^7) := by
  let d : {x : Input R // MissRay x b i} → Input R := Subtype.val
  have a := Key.missing (fun x => pole (d x) b) (fun x => (d x).pt i) (R := R) (fun x => x.property)
  have v := Key.free h.order (fun x => pole (d x) (!b))
  have r := Key.free h.order (fun x => (d x).r)
  apply (a.and ((readRowFrom h d i).and (v.and r))).budget (le_of_eq (by ring))
  rintro x y ⟨⟨eb,ei⟩,e,eb',er⟩
  exact Subtype.ext (poles_ext b (e ei) eb eb' er)

theorem missZero_le : Budget (MissZero (R := R)) (missingCount (dual R) * q^7) := by
  let d : {x // MissZero (R := R) x} → Input R := Subtype.val
  have a := Key.missing (fun x => (d x).g) (fun x => axis (d x)) (R := dual R) (fun x => x.property.2)
  have ku := Key.nbr h.points (fun x => (d x).U) (fun x => axis (d x))
    (fun x => (common_spec x.property.1).1)
  have kv := Key.nbr h.points (fun x => (d x).V) (fun x => axis (d x))
    (fun x => (common_spec x.property.1).2)
  have r := Key.free h.order (fun x => (d x).r)
  apply (a.and ((readPts h d).and (ku.and (kv.and r)))).budget (le_of_eq (by ring))
  rintro x y ⟨⟨eg,ei⟩,ep,eu,ev,er⟩
  exact Subtype.ext (Input.ext eg (ep eg) (eu ei) (ev ei) er)

theorem missTip0_le : Budget (MissTip0 (R := R)) (missingCount (dual R) * q^7) := by
  let d : {x // MissTip0 (R := R) x} → Input R := Subtype.val
  have a := Key.missing (fun x => (d x).r) (fun x => axis (d x)) (R := dual R) (fun x => x.property.2)
  have ku := Key.nbr h.points (fun x => (d x).U) (fun x => axis (d x))
    (fun x => (common_spec x.property.1).1)
  have kv := Key.nbr h.points (fun x => (d x).V) (fun x => axis (d x))
    (fun x => (common_spec x.property.1).2)
  apply (a.and ((readRow h d).and (ku.and kv))).budget (le_of_eq (by ring))
  rintro x y ⟨⟨er,ei⟩,⟨eg,ep⟩,eu,ev⟩
  exact Subtype.ext (Input.ext eg ep (eu ei) (ev ei) er)

theorem missTip_le (i : Fin 3) : Budget (fun x : Input R => MissTip x i)
    (missingCount (dual R) * q^7) := by
  let d : {x : Input R // MissTip x i} → Input R := Subtype.val
  have a := Key.missing (fun x => (d x).r) (fun x => ray (d x) false i) (R := dual R)
    (fun x => x.property.2)
  have ku := Key.nbr h.points (fun x => (d x).U) (fun x => ray (d x) false i)
    (fun x => (common_spec x.property.1).1)
  have kp := Key.nbr h.points (fun x => (d x).pt i) (fun x => ray (d x) false i)
    (fun x => (common_spec x.property.1).2)
  have v := Key.free h.order (fun x => (d x).V)
  apply (a.and (ku.and (kp.and ((readRowFrom h d i).and v)))).budget (le_of_eq (by ring))
  rintro x y ⟨⟨er,el⟩,eu,ep,e,ev⟩
  exact Subtype.ext (poles_ext false (e (ep el)) (eu el) ev er)

theorem undefined_le : Budget (Undefined (R := R))
    ((7 * missingCount R + 5 * missingCount (dual R)) * q^7) := by
  have k := (missUV_le h).or ((Budget.indexed fun b => Budget.indexed fun i => missRay_le h b i).or
    ((missZero_le h).or ((missTip0_le h).or (Budget.indexed (missTip_le h)))))
  apply k.trans_eq
  simp only [Fintype.card_fin, Fintype.card_bool]
  ring

end Erdos713.WGeo.Cover
