import Submission.Core
import Submission.StatusGraph
import Submission.Registry

/-! The graph on status words induces a stable symmetric obstruction relation. -/
namespace E595
open E595Status
universe u

theorem status_exists25 {L : Type u} (B : SimpleGraph L) [Nonempty L] :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
        ∀ c : V → V → ℕ, SymmColor c → Safe G c → ∃ R : L → L → Set ℕ,
        SymmColor R ∧ ∀ d S, Wild B S → (∀ l ∈ S, B.Adj d l) →
        ∃ f : L → ℕ, (∀ l ∈ S, f l ∉ R d l) ∧
          (∀ l ∈ S, ∀ k ∈ S, f l = f k → f l ∈ R l k) := by
  classical
  let Q := L × Center B
  let K := ULift.{u} (Option ℕ)
  let alt (q : Q) : Slot B := centerSlot q.1 q.2
  obtain ⟨J,ord,wf,hJ⟩ := E595Registry.exists_registry (Slot B) L K Q (pointSlot B) alt
  let _ := ord
  let _ := wf
  let V := J → Letter B
  let G := graph J B
  refine ⟨V, G, graph_free J B, ?_⟩
  intro c _ hsafe
  let tr (w : V) (x : J → Slot B) (l : L) : K :=
    .up (if G.Adj w (row x l) then some (c w (row x l)) else none)
  let pick (x : J → Slot B) (q : Q) : V := row x q.1
  obtain ⟨b,M,hb⟩ := hJ V tr pick
  let R (d l : L) : Set ℕ := { n | ∃ w ∈ M, tr w b d = .up (some n) ∧ tr w b l = .up (some n) }
  refine ⟨R, fun i j => Set.ext (fun n => ?_), ?_⟩
  · exact ⟨fun ⟨w,hw,hd,hl⟩ => ⟨w, hw, hl, hd⟩,fun ⟨w,hw,hl,hd⟩ => ⟨w,hw,hd,hl⟩⟩
  · intro d S hW hd
    let F : Center B := ⟨S,isTF_of_cliqueFreeOn B S hW.1⟩
    let q : Q := (d,F)
    obtain ⟨t,x,hp,hx,hy,hm,hr⟩ := hb q
    let v := row x d
    have he (l : L) (hl : l ∈ S) : G.Adj v (row b l) :=
      row_adj t F hx hy hp (hd l hl) hl
    let f (l : L) := c v (row b l)
    have ht (l : L) (hl : l ∈ S) : tr (pick x q) b l = .up (some (f l)) := by
      change ULift.up (if G.Adj v (row b l) then _ else _) = _
      rw [if_pos (he l hl)]
    have decode {w : V} {z : J → Slot B} {l n} (h : tr w z l = .up (some n)) :
        G.Adj w (row z l) ∧ c w (row z l) = n := by
      have h' := congrArg ULift.down h
      simpa [tr,apply_ite] using h'
    refine ⟨f, ?_, ?_⟩
    · intro l hl hn
      obtain ⟨w,hw,h₁,h₂⟩ := hn
      have h₁' : tr w x d = .up (some (f l)) := (congrFun (hm w hw) d).trans h₁
      obtain ⟨haw,hcw⟩ := decode h₁'
      obtain ⟨haw',hcw'⟩ := decode h₂
      exact hsafe w v (row b l) haw haw' (he l hl) (hcw.trans hcw'.symm) hcw'
    · intro l hl k hk eq
      exact hr l k (.up (some (f l))) (ht l hl) (eq.symm ▸ ht k hk)
end E595
