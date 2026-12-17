"""Thermodynamic-limit transfer matrices for binary spins (Python 3.10+).

Run with py -X utf8 -B scripts/gibbs_c.py from the project root.
All numbers in this experiment are floating point. Mathematical proofs are
separate. J is dimensionless: log weight = sum_x sum_{k=1}^R J_k s_x s_{x+k}.
Global spin-flip symmetry imposes zero field. K(h)=E[s_0 s_h].
s in (0,1) scales the off-diagonal autocorrelations of the stationary
opposite-spin iid dimer process. There is no periodic box in this calculation.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import eig, solve
from scipy.optimize import least_squares



def out(line):
    print(line, flush=True)


def bits(num, length):
    return 2.0 * ((np.arange(num)[:, None] >> np.arange(length)) & 1) - 1.0


def phase_uncertainty(n):
    """H(phase | n consecutive spins), bits, for the iid dimer process."""
    m = n // 2
    if n % 2:
        return 2.0**(-m)
    binary_entropy_third = np.log2(3.0) - 2.0 / 3.0
    return (1.5 * binary_entropy_third) * 2.0**(-m)


def dimer_entropy_bound(r):
    """Markovization keeps all length r+1 marginals."""
    return .5 + phase_uncertainty(r) - phase_uncertainty(r+1)


def dimer_check(r):
    """Enumerate all words and compare their entropy to the phase formula."""
    hs = []
    for n in (r, r+1):
        w = bits(1 << n, n)
        p = np.zeros(len(w))
        for a in (0, 1):
            # Complete dimers start at a, a+2, ...
            inds = np.arange(a, n-1, 2, dtype=int)
            valid = np.all(w[:, inds] != w[:, inds+1], axis=1)
            p[valid] += .5 * 2.0**(-(n-len(inds)))
        assert abs(p.sum()-1) < 1e-13
        for k in range(n):
            assert abs(p @ (w[:, 0] * w[:, k]) - (1., -.5, 0.)[min(k,2)]) < 1e-13
        nz = p[p > 0]
        h = -nz @ np.log2(nz)
        assert abs(h - (1 + (n+1)/2 - phase_uncertainty(n))) < 1e-13
        hs.append(h)
    assert abs(hs[1] - hs[0] - dimer_entropy_bound(r)) < 1e-13


class Transfer:
    def __init__(self, r):
        self.r = r
        self.n = 1 << r
        self.rows = np.arange(self.n)[:, None]
        self.cols = (2*self.rows + np.arange(2)) % self.n
        self.s = bits(self.n, r)  # newest spin in column 0

    def perron(self, j):
        # T[i,b] emits b, moves to state (2*i+b) mod 2^r.
        t = np.zeros((self.n, self.n))
        t[self.rows, self.cols] = np.exp((self.s @ j)[:, None]*np.array([-1,1]))
        w, left, right = eig(t, left=True, right=True, check_finite=False)
        k = w.real.argmax()
        lam = w[k].real
        a = abs(left[:, k].real)
        b = abs(right[:, k].real)
        # Relative errors on very rare contexts can overwhelm the eigensolver's
        # absolute accuracy. Extra nonnegative transfer steps correct these entries.
        a = (a + a[::-1])/2
        b = (b + b[::-1])/2
        for _ in range(2*self.r+4):
            a = (a @ t) / lam
            b = (t @ b) / lam
        assert lam > 0 and a.min() > 0 and b.min() > 0
        pi = a*b
        pi /= pi.sum()
        p = t * b[None,:] / (lam*b[:,None])
        edge = pi[:,None] * p[self.rows, self.cols]
        moments = self.s.T @ (edge[:,1] - edge[:,0])
        return moments, np.log(lam), pi, p

    def fit(self, scale, start):
        target = np.zeros(self.r)
        target[0] = -scale/2
        def residual(j):
            return self.perron(j)[0] - target
        sol = least_squares(residual, start, xtol=2e-13, ftol=2e-13, gtol=2e-14,
                            max_nfev=160, jac="3-point")
        assert sol.success and max(abs(sol.fun)) < 1e-8, (scale,self.r,sol)
        return sol.x

    def dlr_error(self, p, j):
        # For every 2r-spin environment, compare conditional log odds
        # computed from forward transitions to the pair Hamiltonian.
        r = self.r
        words = np.arange(self.n**2)
        past, future = words // self.n, words % self.n
        def weight(center):
            state = past
            result = np.zeros(len(words))
            for t in range(r+1):
                nxt = center if t == 0 else (future >> (r-t)) & 1
                new = (2*state + nxt) % self.n
                result += np.log(p[state,new])
                state = new
            return result
        odds = 2 * (self.s[past] + self.s[future, ::-1]) @ j
        return max(abs(weight(1)-weight(0)-odds))

    def audit(self, j, scale):
        r = self.r
        m, pressure, pi, p = self.perron(j)
        sigma = self.s[:,0]
        norm_err = max(abs(pi.sum()-1), max(abs(p.sum(axis=1)-1)),
                       max(abs(pi @ p - pi)), abs(pi@sigma))
        assert norm_err < 2e-8
        mask = p > 0
        assert mask.sum() == self.n * 2
        entropy = -(pi[:,None]*p)[mask] @ np.log2(p[mask])
        assert abs(entropy - (pressure - m@j) / np.log(2)) < 1e-7
        entropy_lower = scale*dimer_entropy_bound(r) + 1-scale
        assert entropy + 2e-7 >= entropy_lower > .5
        dlr = self.dlr_error(p,j)
        assert dlr < 1e-7
        # Thermodynamic-limit correlations via powers of the Markov kernel.
        v = sigma.copy()
        c = []
        for _ in range(65):
            c.append((pi*sigma) @ v)
            v = p@v
        c = np.array(c)
        assert max(abs(m-c[1:r+1])) < 1e-8
        assert abs(c[0]-1) < 1e-8
        target = np.zeros_like(c)
        target[:2] = [1, -scale/2]
        err = max(abs(c[:r+1]-target[:r+1]))
        assert err < 1e-8
        tail = max(abs(c[r+1:]))
        # Zero-frequency susceptibility includes the *infinite* tail.
        # Subtract the rank-one stationary projector before inversion.
        z = solve(np.eye(self.n)-p+pi[None,:],sigma)
        susceptibility = 2*((pi*sigma)@z)-1
        assert susceptibility > 0
        # For r >= 2, K2=0 and the event "three equal" has mass (1-scale)/4.
        # Given equal endpoints the center matches them with probability at
        # least 1/(1+exp(4*sum |J|)), hence the displayed coupling lower bound.
        total = sum(abs(j))
        lower = .25*np.log((1+scale)/(1-scale))
        assert total >= lower-1e-7
        assert abs((1+2*c[1]+c[2])/4 - (1-scale)/4) < 1e-8
        out(f"{r} {scale:.4f} {norm_err:.2e} {dlr:.2e} {err:.2e} "
            f"{tail:.7g} {susceptibility:.8f} {entropy:.8f} {entropy_lower:.8f} "
            f"{total:.7f} {lower:.7f}  " + ",".join(f"{t:.9g}" for t in j))


if __name__ == "__main__":
    out("Infinite stationary spin chains, K1=-s/2, K2=...=KR=0, no external field")
    out("R s norm_err DLR_err lag_err tail_max_to_64 S(0) h_bits h_lower_bits "
        "sum_abs_J J_lower J_vector")
    for r in (2,3,4,5,6):
        dimer_check(r)
        tm = Transfer(r)
        j = np.zeros(r)
        for scale in (.90,.99,.999,.9999):
            j = tm.fit(scale,j)
            tm.audit(j,scale)
    out("tail_max_to_64 samples lags R+1,...,64. S(0) uses the resolvent.")
    out("OK")
