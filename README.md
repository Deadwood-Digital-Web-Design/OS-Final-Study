# OS Final Search

Searchable study site for Computer Operating Systems (NCMC). Search quiz answers, key facts, key terms and textbook notes, plus a Calculator tab (base conversion, bus rate, data size, RAID, transfer time and more).

## Run it locally

The page loads `data.json`, so open it through a local server (double-clicking the file won't work):

```
python -m http.server 8000
```

Then go to http://localhost:8000.

## Put it online (GitHub Pages)

Repo Settings > Pages > Deploy from a branch > `main` / `/ (root)`.

The "AI overview" card only works inside Claude. Anywhere else the site falls back to the offline "Possible answer" card, and everything else works the same.
