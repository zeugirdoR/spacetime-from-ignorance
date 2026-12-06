# Deploying the New `omega0.xyz` Portal (Replacing WordPress Safely)

This `portal/` directory contains a zero-dependency, static HTML5 + KaTeX + Interactive Canvas portal (`index.html`) designed to replace the Bitnami WordPress landing page at `https://omega0.xyz/` **without breaking any legacy URLs under `https://omega0.xyz/omega8008/`**.

## Option A: Direct Drop-In on the Existing `omega0.xyz` Server (Recommended — Keeps `/omega8008/` Intact in 30 Seconds)
On your `omega0.xyz` host (Bitnami Apache/Nginx):
1. Back up the old WordPress root directory (e.g. `/opt/bitnami/apps/wordpress/htdocs` or `/var/www/html`):
   ```bash
   sudo cp -a /opt/bitnami/wordpress /opt/bitnami/wordpress.bak.2026
   ```
2. Keep the `/omega8008` directory/alias exactly where it currently sits, and copy `portal/index.html` into the document root (removing/disabling WordPress `index.php` and the Bitnami banner):
   ```bash
   sudo mv index.php index.php.disabled
   sudo cp index.html /var/www/html/index.html
   sudo /opt/bitnami/ctlscript.sh restart apache
   ```
   Every historical link (`https://omega0.xyz/omega8008/ignorance/ignorance03.pdf`, `zhu98.pdf`, `Sim.pdf`, `CIC/`, `bitnets/`, etc.) continues resolving identically, while `https://omega0.xyz/` loads instantly in `< 30ms` with zero PHP/MySQL attack surface.

## Option B: GitHub Pages (`zeugirdoR/spacetime-from-ignorance`)
1. In GitHub repository **Settings -> Pages**, select **Deploy from a branch -> `main` -> `/docs` (or `/portal`)**, and set Custom Domain to `omega0.xyz` (if you also copy `/omega8008` static files to a storage bucket or sub-repo).
