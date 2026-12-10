import FormalConjecturesUtil
namespace Pivot
def frame {R ι : Type*} {m : ℕ} (v : ι → R) (B : Matrix ι (Fin m) R) : Matrix ι (Fin (m+1)) R := fun i => Fin.cons (v i) (B i)
@[simp] theorem frame_zero {R ι : Type*} {m : ℕ} (v : ι → R) (B : Matrix ι (Fin m) R) (i : ι) : frame v B i 0 = v i := rfl
@[simp] theorem frame_succ {R ι : Type*} {m : ℕ} (v : ι → R) (B : Matrix ι (Fin m) R) (i : ι) (j : Fin m) : frame v B i j.succ = B i j := rfl
end Pivot