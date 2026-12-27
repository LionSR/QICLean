"""Twist reflection positivity (arXiv:2502.14421, Sec. 3.2.3): exact SU(2) values of w, X, Y on the periodic
L x L lattice by the character expansion, and the least eigenvalue of the 3x3 twist matrix.
Usage: python3 twist_torus2d.py 2,3,4"""
import numpy as np, sys
from scipy.special import iv
# SU(2), Wilson action f(U) = exp(beta cos theta) (= exp(beta/2 tr U)).
def fhat(beta, jmax):
    # normalized coefficient f_j/d_j with f = sum_j fhat_j chi_j, fhat_j = int f chi_j dU = 2(2j+1) I_{2j+1}(beta)/beta
    j2 = np.arange(0, 2 * jmax + 1)  # 2j
    return np.array([2 * iv(n + 1, beta) / beta for n in j2])  # = fhat_j / d_j
def run(beta, L, jmax=40, n=120):
    V = L * L
    a = fhat(beta, jmax)            # a_j = fhat_j / d_j
    d = np.arange(1, 2 * jmax + 2)  # d_j = 2j+1
    c = a ** (V - 2) / d            # torus coefficient for chi_j(U1 U2)
    # quadrature: theta1, theta2 in (0, pi) with weight sin^2; cos(alpha) in [-1, 1]
    x, wx = np.polynomial.legendre.leggauss(n)
    th = (x + 1) * np.pi / 2; wth = wx * np.pi / 2 * (2 / np.pi) * np.sin(th) ** 2
    ca, wca = np.polynomial.legendre.leggauss(n); wca = wca / 2
    T1, T2, CA = np.meshgrid(th, th, ca, indexing='ij')
    W = wth[:, None, None] * wth[None, :, None] * wca[None, None, :]
    f = np.exp(beta * np.cos(T1)) * np.exp(beta * np.cos(T2))
    cosV = np.cos(T1) * np.cos(T2) - np.sin(T1) * np.sin(T2) * CA      # (1/2) tr U1 U2
    cosVm = np.cos(T1) * np.cos(T2) + np.sin(T1) * np.sin(T2) * CA     # (1/2) tr U1 U2^{-1}
    thV = np.arccos(np.clip(cosV, -1, 1))
    s = np.sin(thV); s = np.where(s < 1e-12, 1e-12, s)
    kern = sum(c[k] * np.sin((k + 1) * thV) / s for k in range(len(c)))
    p = W * f * kern
    Z = p.sum()
    w = (p * np.cos(T1)).sum() / Z
    Y = (p * cosV).sum() / Z
    X = (p * cosVm).sum() / Z
    M = np.array([[1, w, w], [w, X, Y], [w, Y, X]])
    return w, X, Y, np.linalg.eigvalsh(M).min()
if __name__ == "__main__":
    for L in [int(a) for a in sys.argv[1].split(',')]:
        for beta in [0.5, 1.0, 2.0, 4.0]:
            w, X, Y, ev = run(beta, L)
            print(f"L={L} beta={beta}: w={w:.6f} X={X:.6f} Y={Y:.6f} X-Y={X-Y:.3e} X+Y-2w^2={X+Y-2*w*w:.3e} mineig={ev:.3e}")
